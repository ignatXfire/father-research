import Father.Search.Reuse
import Father.World.ReuseFixture
import Father.Inference.FiniteReplay
import Father.Inference.TraceTable

namespace Father.ReuseExperiment
open Language Search Composition Bounded Reuse DAG DAGJson Evidence Lean

def limits : Limits := ⟨2,5,150,2000⟩
def workCap : Nat := 2000000
def emit (kind : String) (fields : List (String × Json)) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn ((Json.mkObj (("kind",toJson kind)::fields)).compress)
  stdout.flush
def metric (phase : String) (fields : List (String × Json)) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.putStrLn ((Json.mkObj (("kind",toJson "resource")::("phase",toJson phase)::fields)).compress)
  stderr.flush
def ids (programs : List Expr) : Json := toJson (programs.map structuralId)
def require (claim : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError claim)

def enumerate (phase : String) (atoms : List Expr) (cap : Nat := workCap) : IO (List Expr) := do
  let start ← IO.monoMsNow
  let result := Bounded.generate atoms limits cap
  let programs := result.machine.pool.candidates.map Candidate.program
  let elapsed := (← IO.monoMsNow)-start
  emit "bounded_search" [("phase",toJson phase),("budget",toJson [2,5,150,2000,cap]),
    ("work_ticks",toJson result.ticks),("proposals_generated",toJson result.machine.generated),
    ("proposals_accepted",toJson programs.length),("stop_reason",toJson (reprStr result.reason)),
    ("candidates_evaluated",toJson (0 : Nat)),("metrics_stream",toJson "stderr resource rows")]
  metric phase [("wall_time_ms",toJson elapsed),
    ("peak_memory_estimate_ast_nodes",toJson (programs.foldl (fun n p => n + nodes p) 0)),
    ("peak_memory_estimate_scope",toJson "accepted AST node occurrences; excludes runtime/proof-erased list cells and frozen basis"),
    ("work_ticks",toJson result.ticks)]
  pure programs

def fitFamily (phase : String) (programs : List Expr) (samples : List Transition) : IO (List Expr) := do
  let start ← IO.monoMsNow
  let family := minimumDescriptions programs samples
  emit "task_search" [("phase",toJson phase),("candidates_evaluated",toJson programs.length),
    ("candidate_sample_evaluations",toJson (programs.length*samples.length)),
    ("minimum_description_candidates",ids family),("holdout_used",toJson false)]
  metric phase [("wall_time_ms",toJson ((← IO.monoMsNow)-start))]
  pure family

def payload (sample : Transition) : BitSeq :=
  List.replicate sample.before.length true ++ [false] ++ sample.before ++ sample.after

def prediction (programs : List Expr) (samples : List Transition) :
    Fin programs.length → Fin samples.length → BitSeq :=
  fun h key => let sample := samples.get key
    payload ⟨sample.before,eval (programs.get h) sample.before⟩

@[noinline] def buildCache (p : Fin n → Fin k → BitSeq) : Vector (Vector BitSeq k) n :=
  Vector.ofFn (fun h => Vector.ofFn (p h))

def cached (table : Vector (Vector BitSeq k) n) (h : Fin n) (key : Fin k) : BitSeq :=
  (table.get h).get key

theorem cached_correct (p : Fin n → Fin k → BitSeq) (h : Fin n) (key : Fin k) :
    cached (buildCache p) h key = p h key := by
  simp [cached,buildCache,Vector.get]
  congr 1 <;> apply Fin.ext <;> rfl

def resolve (context count source : Nat) : Option (Fin count) :=
  let base := 100*(context+1)
  let canonical := if source ≥ 10000 then source-10000 else source
  if _lower : base ≤ canonical then
    if upper : canonical-base < count then some ⟨canonical-base,upper⟩ else none
  else none

/-- A pure stored archive is built before the model; its same Input objects are replayed.
No derived fragment is an argument of Evidence.step here. -/
def inputJson : Input → Json
  | .external delivery observation => Json.mkObj [("type",toJson "external"),
      ("delivery",toJson delivery),("source_token",toJson observation.source),
      ("payload",toJson (ReuseFixture.textBits observation.payload))]
  | .derived parents bits => Json.mkObj [("type",toJson "derived"),
      ("roots",toJson parents.roots),("payload",toJson (ReuseFixture.textBits bits))]

def replay (context : Nat) (programs : List Expr) (samples : List Transition)
    (allowImpossible : Bool := false) : IO Unit := do
  let replayBegin ← IO.monoMsNow
  let archive := samples.zipIdx |>.map (fun (sample,index) =>
    Input.external (1000*context+index) ⟨100*(context+1)+index,payload sample⟩)
  let cache := buildCache (prediction programs samples)
  let model := TraceTable.model (cached cache)
    (resolve context samples.length) (fun _ => 1)
  emit "model_prepared" [("context",toJson context),("hypotheses",toJson programs.length),
    ("joint_rows",toJson model.rows.length),("cache_is_explicit_data_value",toJson true)]
  let some initial := start model | throw (IO.userError "nonpositive initial model; archive retained")
  emit "table_backend" [("context",toJson context),("hypotheses",toJson programs.length),
    ("joint_outcome_rows",toJson model.rows.length),("global_program_merging",toJson false),
    ("support_equivalence_theorem",toJson "Father.TraceTable.support_equivalent forall records h")]
  let mut state := initial
  for input in archive do
    let before := belief state
    let outcome := step state input
    let after := belief outcome.state
    let totalBefore := before.sum
    let totalAfter := after.sum
    emit "belief_replay" [("context",toJson context),
      ("raw_input",inputJson input),("old_masses",toJson before),("new_masses",toJson after),
      ("old_normalized",toJson (before.map (fun m => s!"{m}/{totalBefore}"))),
      ("new_normalized",toJson (after.map (fun m => s!"{m}/{totalAfter}"))),
      ("status",toJson (reprStr outcome.status)),("ledger",toJson ((ledger outcome.state).map Fin.val)),
      ("pending",toJson outcome.state.pending.length),("prior",toJson "one per syntax; new model; no previous posterior argument")]
    state := outcome.state
  let weights := belief state
  let paired := programs.zip weights
  let classes := dedup (programs.map SemanticIdentity.knownRepresentative)
  for representative in classes do
    let mass := SemanticIdentity.classMass representative paired
    if 0 < mass then
      emit "known_semantic_class" [("context",toJson context),("representative",toJson (structuralId representative)),
        ("mass",toJson mass),("total",toJson weights.sum),
        ("members",toJson ((paired.filter (fun (p,w) => 0 < w &&
          SemanticIdentity.knownRepresentative p == representative)).map
            (fun (p,w) => (structuralId p,w)))),
        ("relationship_to_other_classes",toJson "unknown unless explicit proof; finite agreement is not semantic proof")]
  let direct := programs.map (fun p => if exact p samples then 1 else 0)
  emit "direct_replay_check" [("context",toJson context),("equal",toJson (weights == direct)),
    ("archive_count",toJson archive.length),("pending",toJson state.pending.length),
    ("full_posterior_defined",toJson (decide (0 < direct.sum)))]
  if 0 < direct.sum then require "jointly feasible archive must agree with direct replay" (weights == direct)
  else
    require "unexpected infeasibility in a positive fixture" allowImpossible
    require "impossible archive was discarded" (!state.pending.isEmpty)
  if let some first := archive.head? then
    let duplicate := step state first
    require "archive replay amplified evidence" (belief duplicate.state == weights)
  let unknown := step state (.external 999999 ⟨0,[]⟩)
  let impossible := step initial (.external 999998 ⟨100*(context+1),[]⟩)
  let derived := FiniteReplay.runInputs state
    (List.replicate 100 (.derived (.external (100*(context+1))) []))
  let conflictInput : Input := .external 999997 ⟨10000+100*(context+1),[]⟩
  let conflict := step state conflictInput
  let unknownPreserved := belief unknown.state == weights
  let impossiblePreserved := belief impossible.state == belief initial
  let derivedPreserved := belief derived == weights
  emit "provenance_negative" [("context",toJson context),
    ("unknown_status",toJson (reprStr unknown.status)),("impossible_status",toJson (reprStr impossible.status)),
    ("derived_count",toJson (100 : Nat)),
    ("unknown_preserved",toJson unknownPreserved),
    ("impossible_preserved",toJson impossiblePreserved),
    ("derived_preserved",toJson derivedPreserved),
    ("conflict_status",toJson (reprStr conflict.status)),("conflicting_input",inputJson conflictInput),
    ("conflict_preserved",toJson (belief conflict.state == weights))]
  require "negative provenance changed belief" (unknownPreserved && impossiblePreserved && derivedPreserved)
  require "conflicting payload changed belief" (belief conflict.state == weights)
  metric s!"replay_context_{context}" [("wall_time_ms",toJson ((← IO.monoMsNow)-replayBegin)),
    ("hypotheses",toJson programs.length),("joint_rows",toJson model.rows.length)]

def certifyAll (nodes : List RawNode) (roots : List Nat) (programs : List Expr) : IO Unit := do
  require "root/program count mismatch" (roots.length == programs.length)
  for (p,r) in programs.zip roots do
    require "compiler result failed expansion certificate" ((certify nodes r p).isSome)
  require "graph codec round-trip failed" ((decodeGraph (graphJson nodes roots)).toOption == some (nodes,roots))
  require "tree codec round-trip failed" (programs.all (fun p => (decodeTree 1000 (treeJson p)).toOption == some p))

def holdout (context : Nat) (programs : List Expr) (unrelated : Bool := false) : IO Unit := do
  let samples := ReuseFixture.samples context .holdout unrelated
  for p in programs do
    emit "holdout_score" [("context",toJson context),("unrelated",toJson unrelated),
      ("id",toJson (structuralId p)),("residuals",toJson (samples.map (fun sample => (score p [sample]).residualCost)))]

def benchmark (raw : List RawNode) (roots : List Nat) (programs : List Expr) : IO Unit := do
  let probes := [0,1,2].map (fun context => (ReuseFixture.samples context .holdout).map Transition.before)
  let validateBegin ← IO.monoMsNow
  let some packed := validate raw | throw (IO.userError "benchmark graph invalid")
  require "benchmark root invalid" (roots.all (fun r => r < packed.size))
  metric "benchmark_validation" [("wall_time_ms",toJson ((← IO.monoMsNow)-validateBegin))]
  let beginTree ← IO.monoMsNow
  let mut treeChecksum := 0
  for round in List.range 200 do
    for (p,inputs) in programs.zip probes do
      for input in inputs do
        let output := eval p (rotateLeft input (round % 7))
        treeChecksum := treeChecksum + output.count true
  let treeTime := (← IO.monoMsNow)-beginTree
  let beginDAG ← IO.monoMsNow
  let mut dagChecksum := 0
  for round in List.range 200 do
    for (root,inputs) in roots.zip probes do
      if valid : root < packed.size then
       let key : Fin packed.size := ⟨root,valid⟩
       for input in inputs do
        let output := evaluate packed.graph key (rotateLeft input (round % 7))
        dagChecksum := dagChecksum + output.count true
      else throw (IO.userError "benchmark root invalid")
  let dagTime := (← IO.monoMsNow)-beginDAG
  require "benchmark evaluator mismatch" (treeChecksum == dagChecksum)
  metric "execution_benchmark" [("tree_wall_ms",toJson treeTime),("dag_wall_ms",toJson dagTime),
    ("same_checksum",toJson (treeChecksum == dagChecksum)),("calls_each",toJson (1200 : Nat)),
    ("memoization",toJson false),("primitive_calls_saved",toJson (0 : Nat)),
    ("scope",toJson "one-time validation measured separately; same rotated-input calls; no CPU saving inferred from sharing")]

def run : IO Unit := do
  emit "contract" [("fixture",toJson "FIXTURE_COMMITMENT.json; frozen before search"),
    ("prior",toJson "one per syntax; known class masses aggregated separately; dictionary costs never update belief"),
    ("likelihood",toJson "deterministic exact joint trace, denominator 1"),
    ("representation_trial_cap",toJson (4096 : Nat)),("runtime_memoization",toJson false)]
  let base ← enumerate "plain_basis" ReuseFixture.atoms
  let data0 := ReuseFixture.samples 0 .training ++ ReuseFixture.samples 0 .validation
  let data1 := ReuseFixture.samples 1 .training ++ ReuseFixture.samples 1 .validation
  let f0 ← fitFamily "discovery_context_0" base data0
  let f1 ← fitFamily "discovery_context_1" base data1
  if f0.isEmpty || f1.isEmpty then
    emit "result" [("status",toJson "FAILED"),("reason",toJson "no discovery explanation in fixed budget; fixture unchanged")]
    return
  replay 0 base data0
  replay 1 base data1
  let startDictionary ← IO.monoMsNow
  let library := commonFragments [f0,f1]
  let count := combinationCount [f0,f1]
  let shared := bestShared 4096 [f0,f1]
  emit "fragment_discovery" [("library",ids library),("derived_from_contexts",toJson ([0,1] : List Nat)),
    ("lineage",Json.arr ((library.map (fun fragment => Json.mkObj [
      ("fragment",toJson (structuralId fragment)),
      ("parent_program_ids",ids ((f0 ++ f1).filter (fun p => fragment ∈ fragments p))),
      ("external_source_tokens",toJson ([100,101,102,200,201,202] : List Nat)),
      ("derivation_is_fresh_external_evidence",toJson false)])).toArray)),
    ("external_events_added",toJson (0 : Nat)),("representation_trials",toJson count),
    ("trial_cap_exhausted",toJson (decide (4096 < count))),
    ("best_representation_assignments",toJson (shared.map (fun ps => ps.map structuralId)))]
  let some chosen := shared.head? | do
    emit "result" [("status",toJson "INCONCLUSIVE"),("reason",toJson "representation trial cap or missing explanations")]
    return
  let [chosen0,chosen1] := chosen | throw (IO.userError "expected two discovery storage roots")
  let (oldNodes,oldRoots) := compileMany chosen
  certifyAll oldNodes oldRoots chosen
  metric "dictionary_extract_build" [("wall_time_ms",toJson ((← IO.monoMsNow)-startDictionary)),
    ("compile_node_visits",toJson (chosen.foldl (fun n p => n + nodes p) 0)),
    ("unique_nodes",toJson oldNodes.length),("references_including_roots",toJson (references oldNodes oldRoots))]
  let augmented ← enumerate "library_augmented_basis" (dedup (ReuseFixture.atoms ++ library))
  let newSpace := dedup (base ++ augmented)
  emit "target_prior_committed" [("space_count",toJson newSpace.length),
    ("library_proposals_added",toJson library.length),("program_ids",ids newSpace),
    ("prior_weights",toJson (List.replicate newSpace.length (1 : Nat))),
    ("target_data_used_to_select_space",toJson false)]
  let targetData := ReuseFixture.samples 2 .training ++ ReuseFixture.samples 2 .validation
  let plainTarget ← fitFamily "target_plain" base targetData
  let target ← fitFamily "target_with_library" newSpace targetData
  if target.isEmpty || plainTarget.isEmpty then
    emit "result" [("status",toJson "FAILED"),("reason",toJson "target unexplained in fixed budget")]
    return
  replay 2 newSpace targetData
  let appendedChoices := bestAppend oldNodes oldRoots target
  let some last := appendedChoices.head? | throw (IO.userError "no append representation")
  let (allNodes,lastRoot) := compile oldNodes last
  let allRoots := oldRoots ++ [lastRoot]
  let allPrograms := chosen ++ [last]
  certifyAll allNodes allRoots allPrograms
  require "dictionary append changed existing definitions" (oldNodes.isPrefixOf allNodes)
  let some baseline0 := f0.head? | throw (IO.userError "missing baseline context 0")
  let some baseline1 := f1.head? | throw (IO.userError "missing baseline context 1")
  let some baseline2 := plainTarget.head? | throw (IO.userError "missing baseline context 2")
  let baselinePrograms := [baseline0,baseline1,baseline2]
  let baselineBytes := forestBytes baselinePrograms
  let encodedBytes := bytes (graphJson allNodes allRoots)
  let sharedNodes := sharedCompositeNodes allNodes allRoots
  let adopted := encodedBytes < baselineBytes && !sharedNodes.isEmpty && !library.isEmpty
  emit "dictionary_reuse" [("adopted",toJson adopted),
    ("adoption_criterion",toJson "serialized description bytes only; search and runtime charged separately"),
    ("baseline_storage_programs",ids baselinePrograms),("baseline_forest",forestJson baselinePrograms),
    ("chosen_storage_programs",ids allPrograms),("belief_alternatives_retained",toJson true),
    ("old_nodes",toJson oldNodes.length),("new_nodes",toJson allNodes.length),
    ("roots",toJson allRoots),("shared_composite_node_ids",toJson sharedNodes),
    ("baseline_best_found_forest_bytes",toJson baselineBytes),("dag_bytes",toJson encodedBytes),
    ("baseline_ast_nodes",toJson (baselinePrograms.foldl (fun n p => n + nodes p) 0)),
    ("dag_unique_nodes",toJson allNodes.eraseDups.length),
    ("paid_references_including_roots",toJson (references allNodes allRoots)),
    ("physical_heap_saving_claimed",toJson false),
    ("learned_definition_nodes",Json.arr ((library.map (fun fragment => Json.mkObj [
      ("fragment",toJson (structuralId fragment)),
      ("existing_node_ids",toJson ((List.range oldNodes.length).filter
        (fun index => (certify allNodes index fragment).isSome))),
      ("all_three_roots_reach_same_node",toJson (sharedNodes.any (fun index =>
        (certify allNodes index fragment).isSome && allRoots.all (fun root => index ∈ reachable allNodes root))))
      ])).toArray)),
    ("dictionary",graphJson allNodes allRoots)]
  let residualMatrix := allPrograms.map (fun p =>
    [data0,data1,targetData].map (fun data => (score p data).residualCost))
  let distinctTasks := ((List.range 3).all (fun i => (List.range 3).all (fun j =>
    if i == j then true else ((residualMatrix[i]?).getD [])[j]?.getD 0 > 0)))
  emit "context_distinction" [("residual_matrix",toJson residualMatrix),
    ("off_diagonal_positive",toJson distinctTasks),
    ("interpretation",toJson "three different executable task transformations; not one program on three scales")]
  emit "holdout_opened" [("search_and_storage_choice_finished",toJson true)]
  holdout 0 f0
  holdout 1 f1
  holdout 2 target
  let holdoutAll := exact chosen0 (ReuseFixture.samples 0 .holdout) &&
    exact chosen1 (ReuseFixture.samples 1 .holdout) && exact last (ReuseFixture.samples 2 .holdout)
  benchmark allNodes allRoots allPrograms
  let negative0 ← fitFamily "unrelated_0" base
    (ReuseFixture.samples 0 .training true ++ ReuseFixture.samples 0 .validation true)
  let negative1 ← fitFamily "unrelated_1" base
    (ReuseFixture.samples 1 .training true ++ ReuseFixture.samples 1 .validation true)
  let negative2 ← fitFamily "unrelated_2" base
    (ReuseFixture.samples 2 .training true ++ ReuseFixture.samples 2 .validation true)
  let negativeLib := commonFragments [negative0,negative1,negative2]
  let negativeShared := bestShared 4096 [negative0,negative1,negative2]
  let negativeBaseline := match negative0.head?,negative1.head?,negative2.head? with
    | some a,some b,some c => forestBytes [a,b,c]
    | _,_,_ => 0
  let negativeDAG := match negativeShared.head? with | none => 0 | some ps => dagBytes ps
  emit "negative_unrelated" [("library",ids negativeLib),("baseline_bytes",toJson negativeBaseline),
    ("dag_bytes",toJson negativeDAG),("adopted",toJson (!negativeLib.isEmpty && negativeDAG < negativeBaseline))]
  let noisy := ReuseFixture.corrupt data0
  let noiseFamily ← fitFamily "controlled_corruption" base noisy
  emit "negative_corruption" [("explanations",ids noiseFamily),
    ("pending",toJson noiseFamily.isEmpty),("noise_classification",toJson "known test corruption; unknown residual is not automatically noise")]
  if noiseFamily.isEmpty then replay 3 base noisy true
  let insufficient ← enumerate "insufficient_work_budget" ReuseFixture.atoms 1
  let insufficientFits := insufficient.filter (fun p => exact p data0)
  emit "negative_budget" [("explanations",ids insufficientFits),("reuse_adopted",toJson false)]
  let p := Expr.seq .invert (.rotate 7)
  let q := Expr.seq (.rotate 7) .invert
  emit "semantic_representation_control" [("syntax_ids",ids [p,q]),
    ("program_masses",toJson ([1,1] : List Nat)),("proven_class_mass",toJson (SemanticIdentity.classMass p [(p,1),(q,1)])),
    ("function_prior_one_representation",toJson "1/2"),("function_prior_two_representations",toJson "2/3"),
    ("new_external_events",toJson (0 : Nat))]
  emit "result" [("status",toJson (if adopted && holdoutAll && distinctTasks then "PASSED" else "FAILED")),
    ("scope",toJson "bounded grammar; actual shared composite across three task programs; no intelligence or CPU-saving claim"),
    ("confirmed_holdout",toJson holdoutAll)]

end Father.ReuseExperiment
