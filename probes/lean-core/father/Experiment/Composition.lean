import Father.Search.Composition
import Father.Inference.FiniteReplay
import Father.World.CompositionFixture
import Lean.Data.Json

namespace Father.CompositionExperiment
open Language Search Composition Evidence
open Lean

def atoms : List Expr := primitiveCandidates 64
def budgets : List Nat := [3, 6, 9, 12]
def limits (cost : Nat) : Limits := ⟨1, 3, cost, 500⟩
/-- Full fixed finite hypothesis space; NO sample argument and NO score selection. -/
def space : List Expr := dedup (atoms ++ generate atoms (limits 12))

def pairPayload (input output : BitSeq) : BitSeq :=
  List.replicate input.length true ++ [false] ++ input ++ output

def predictions (programs : List Expr) (inputs : Fin k → BitSeq) :
    Fin programs.length → Fin k → BitSeq :=
  fun h key => pairPayload (inputs key) (eval (programs.get h) (inputs key))

/-- Source tokens name presentations of EVENTS, not the persistent channel.
101/201 are aliases of event 500; 102/202 of event 501, both on channel 42. -/
def resolve : SourceId → Option (Fin 2)
  | 101 | 201 => some 0
  | 102 | 202 => some 1
  | _ => none

def inputs (key : Fin 2) : BitSeq :=
  if key.val = 0 then (CompositionFixture.sample 17 11).before
  else (CompositionFixture.sample 29 13).before

def observed (key : Fin 2) : ExternalObservation :=
  let sample := if key.val = 0 then CompositionFixture.sample 17 11
    else CompositionFixture.sample 29 13
  ⟨if key.val = 0 then 101 else 102, pairPayload sample.before sample.after⟩

def makeModel (programs : List Expr) : Model programs.length 2 :=
  FiniteReplay.model (predictions programs inputs) resolve (fun _ => 1)

def receipts : List (Record 2) :=
  [⟨1, 2, observed 1, true⟩, ⟨0, 1, observed 0, true⟩]

def initial (programs : List Expr) : State (makeModel programs) := ⟨[], []⟩
def replay (programs : List Expr) : State (makeModel programs) :=
  FiniteReplay.replayRecords (makeModel programs) receipts

def directMasses (programs : List Expr) : List Nat :=
  programs.map (fun p => if CompositionFixture.training.all
    (fun sample => eval p sample.before == sample.after) then 1 else 0)

def survivors : List Expr := space.filter (fun p =>
  CompositionFixture.training.all (fun sample => eval p sample.before == sample.after))

def jstr (s : String) : Lean.Json := toJson s
def jnat (n : Nat) : Lean.Json := toJson n
def jbits (bits : BitSeq) : Lean.Json :=
  jstr (String.ofList (bits.map (fun b => if b then '1' else '0')))
def jnats (xs : List Nat) : Lean.Json := toJson xs
def emit (kind : String) (fields : List (String × Lean.Json)) : IO Unit :=
  IO.println ((Lean.Json.mkObj (("kind", jstr kind) :: fields)).compress)

def parentIds : Expr → List String
  | .seq a b => [structuralId a, structuralId b]
  | _ => []

def normalized {m : Model n k} (state : State m) : Lean.Json :=
  let weights := belief state
  let denominator := weights.sum
  toJson (weights.map (fun weight => s!"{weight}/{denominator}"))

def likelihoodText : Option Ratio → String
  | none => "undefined: zero conditional support"
  | some ratio => s!"{ratio.numerator}/{ratio.denominator}"

def statusName : Status → String
  | .applied => "applied"
  | .duplicate => "duplicate"
  | .pending .derivedInformation => "pending:derived_information"
  | .pending .unknownDependency => "pending:unknown_dependency"
  | .pending .payloadConflict => "pending:payload_conflict"
  | .pending .impossibleObservation => "pending:impossible_observation"
  | .pending .alreadyPending => "pending:already_pending"

def inputJson : Input → Lean.Json
  | .external delivery observation => Lean.Json.mkObj
      [("type", jstr "external"), ("delivery", jnat delivery),
       ("source_token", jnat observation.source), ("payload", jbits observation.payload)]
  | .derived parents payload => Lean.Json.mkObj
      [("type", jstr "derived"), ("external_roots", jnats parents.roots),
       ("payload", jbits payload)]

def probe (name : String) (state : State (makeModel space)) (input : Input) :
    IO (State (makeModel space)) := do
  let next := step state input
  let beforeWeights := belief state
  let afterWeights := belief next.state
  let beforeTotal := beforeWeights.sum
  let afterTotal := afterWeights.sum
  emit "negative_delivery" [("scenario", jstr name), ("input", inputJson input),
    ("status", jstr (statusName next.status)),
    ("old_masses", jnats beforeWeights), ("new_masses", jnats afterWeights),
    ("old_normalized", toJson (beforeWeights.map (fun m => s!"{m}/{beforeTotal}"))),
    ("new_normalized", toJson (afterWeights.map (fun m => s!"{m}/{afterTotal}"))),
    ("consumed", jnats ((ledger next.state).map Fin.val)),
    ("registered", jnat next.state.records.length), ("pending", jnat next.state.pending.length)]
  pure next.state

def printEvent {programs : List Expr} (context : String) (state : State (makeModel programs))
    (input : Input) : IO (State (makeModel programs)) := do
  let .external delivery observation := input
    | throw (IO.userError "External replay received an internal derivation")
  let some key := resolve observation.source
    | throw (IO.userError "Archive event is not registered in the declared adapter")
  let next := step state input
  let receipt : Record 2 := ⟨key, delivery, observation, true⟩
  emit "external_replay" [("context", jstr context), ("event", jnat (500 + key.val)),
    ("channel", jnat 42), ("source_token", jnat observation.source),
    ("canonical_key", jnat key.val), ("delivery", jnat delivery),
    ("payload", jbits observation.payload), ("status", jstr (statusName next.status)),
    ("old_masses", jnats (belief state)), ("new_masses", jnats (belief next.state)),
    ("old_normalized", normalized state), ("new_normalized", normalized next.state),
    ("conditional_likelihoods", toJson (List.ofFn (fun h => likelihoodText (likelihood state receipt h)))),
    ("consumed", jnats ((ledger next.state).map Fin.val)),
    ("pending", jnat next.state.pending.length)]
  pure next.state

def run : IO Unit := do
  emit "contract" [("grammar", jstr "existing Expr, depth<=1, nodes<=3"),
    ("prior", jstr "weight=1 per unique expression; full space fixed before scoring"),
    ("likelihood", jstr "deterministic joint trace: 0/1 exact equality of input/output payload; K=1; no noise"),
    ("budgets", jnats budgets), ("max_proposals", jnat 500),
    ("universe_count", jnat space.length), ("primitive_count", jnat atoms.length),
    ("holdout_sealed", toJson true)]
  for key in List.finRange 2 do
    let sample := if key.val = 0 then CompositionFixture.sample 17 11
      else CompositionFixture.sample 29 13
    emit "raw_training" [("event", jnat (500 + key.val)), ("channel", jnat 42),
      ("input", jbits sample.before), ("output", jbits sample.after)]
  let mut evaluations := 0
  for p in atoms do
    evaluations := evaluations + CompositionFixture.training.length
    emit "primitive_baseline" [("id", jstr (structuralId p)),
      ("training_residual", jnat (score p CompositionFixture.training).residualCost)]
  let oldFirst ← printEvent "primitive" (initial atoms) (.external 1 (observed 0))
  let old ← printEvent "primitive" oldFirst (.external 2 (observed 1))
  let archive := old.pending.reverse.map Pending.input
  emit "old_context" [("pending", jnat old.pending.length),
    ("normalized", normalized old), ("no_fallback", toJson true)]
  let mut seen := atoms
  for budget in budgets do
    for p in generate atoms (limits budget) do
      unless p ∈ seen do
        seen := seen ++ [p]
        evaluations := evaluations + CompositionFixture.training.length
        emit "candidate_birth" [("id", jstr (structuralId p)), ("parents", toJson (parentIds p)),
          ("serialized_expr", jstr (structuralId p)), ("budget", jnat budget),
          ("nodes", jnat (nodes p)), ("depth", jnat (depth p)),
          ("description_proxy", jnat (codeLength p)),
          ("training_residual", jnat (score p CompositionFixture.training).residualCost),
          ("cumulative_candidate_sample_evaluations", jnat evaluations)]
  emit "search_complete" [("evaluated_unique", jnat seen.length),
    ("search_score_sample_evaluations", jnat evaluations),
    ("survivors", toJson (survivors.map structuralId)),
    ("selection", jstr "no data-selected model subset; all finite-space hypotheses retained"),
    ("holdout_used", toJson false)]
  emit "new_context" [("old_posterior_reused", toJson false),
    ("prior_weights", jnats (belief (initial space))),
    ("ids", toJson (space.map structuralId))]
  emit "archive_replayed" [("origin", jstr "original primitive-context pending inputs"),
    ("inputs", toJson (archive.map inputJson))]
  let mut s2 := initial space
  for input in archive do
    s2 ← printEvent "expanded" s2 input
  emit "replay_direct_check" [("equal", toJson (belief s2 == directMasses space)),
    ("survivor_count", jnat survivors.length), ("pending", jnat s2.pending.length)]
  emit "holdout_opened" [("after_search_complete", toJson true),
    ("seed_lengths", jstr "(43,17),(71,31),(97,1024); fixed before scoring")]
  for (sample, index) in CompositionFixture.holdout.zipIdx do
    emit "raw_holdout" [("event", jnat (600 + index)), ("channel", jnat 42),
      ("input", jbits sample.before), ("output", jbits sample.after)]
  for p in space do
    emit "holdout_scores" [("id", jstr (structuralId p)),
      ("was_primitive", toJson (decide (p ∈ atoms))),
      ("residual_by_sample", jnats (CompositionFixture.holdout.map
        (fun sample => (score p [sample]).residualCost)))]
  let _ ← probe "redelivery" s2 (.external 1000 (observed 0))
  let _ ← probe "registered_source_alias" s2 (.external 1001 ⟨201, (observed 0).payload⟩)
  let _ ← probe "unregistered_source_rename" s2 (.external 1002 ⟨999, (observed 0).payload⟩)
  let _ ← probe "replay_payload_conflict" s2 (.external 1003 ⟨201, []⟩)
  let unexplainable : Input := .external 1004 ⟨101, pairPayload (inputs 0) []⟩
  let pending ← probe "unexplained_after_expansion" (initial space) unexplainable
  let _ ← probe "pending_redelivery" pending unexplainable
  let mut derivedState := s2
  for index in List.range 100 do
    derivedState ← probe s!"derived_{index}" derivedState
      (.derived (.external 101) (observed 0).payload)
  emit "negative_budget" [("cost_budget", jnat 9), ("exact_survivors", jnat
    ((generate atoms (limits 9)).filter (fun p => (score p CompositionFixture.training).residualCost == 0)).length),
    ("fallback", toJson false)]
  emit "negative_duplicate_proposals" [("before", jnat space.length),
    ("after_dedup", jnat (dedup (space ++ space)).length)]
  emit "negative_holdout_violation" [("adapter_rejected", toJson
    ((CompositionFixture.trainingOnly .holdout CompositionFixture.holdout).isNone))]
  emit "limitations" [("claim", jstr "finite composition synthesis in existing grammar; no AGI, universal induction, learned ontology or DAG reuse claim")]

end Father.CompositionExperiment
