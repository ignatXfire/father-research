import Father.Experience.Support

open Father Father.Evidence Father.Experience Father.Experience.Support
open Father.Experience.Deterministic

namespace ExperienceChecks

def master : Master 3 3 where
  prediction h key := if h.val = 0 then [false] else if h.val = 1 then [key.val != 0] else [true]
  resolve token := if bound : token < 3 then some ⟨token, bound⟩
    else if token = 100 then some 0 else none
  prior h := if h.val = 0 then 2 else if h.val = 1 then 1 else 3

def all : List (Fin 3) := [0,1,2]
def m := model master all
def adapter : Adapter := ⟨42,[7,8]⟩
def initial : ContextState m := empty m adapter
def event (id : Nat) (bits : BitSeq) (origin : Origin := .external)
    (dependencies : List Nat := []) : Event :=
  ⟨id,7,42,id,s!"diagnostic-{id}",bits,origin,dependencies⟩
def e0 := event 0 [false]
def e1 := event 1 [true] .intervention
def weights (state : ContextState m) : List Nat := belief state.evidence
def require (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL {name}")
  IO.println s!"PASS {name}"

def run : IO Unit := do
  let first := ingest initial e0
  let second := ingest first.state e1
  require "independent-events-on-one-source" (first.status == .applied && second.status == .applied &&
    weights first.state == [2,1,0] && weights second.state == [0,1,0])
  let duplicate := ingest second.state { e0 with deliveryId := 999, payloadHash := "changed-diagnostic-only" }
  require "duplicate-idempotence-full-payload-authoritative" (duplicate.status == .duplicate &&
    weights duplicate.state == weights second.state && duplicate.state.rawJournal.length == 3)
  let alias := ingest first.state (event 100 [false])
  require "registered-canonical-alias-no-amplification" (alias.status == .duplicate &&
    weights alias.state == weights first.state && ledger alias.state.evidence == [0])
  let derived := ingest second.state (event 2 [true] .derived [0,1])
  require "derived-not-evidence" (derived.status == .pending .derivedInformation &&
    weights derived.state == weights second.state && derived.state.rawJournal.length == 3)
  let poison := ingest initial (event 0 [true] .derived)
  let afterPoison := ingest poison.state e0
  require "derived-cannot-poison-external-binding" (poison.state.bindings.isEmpty &&
    afterPoison.status == .applied && weights afterPoison.state == [2,1,0])
  let dependent := ingest first.state (event 2 [false] .external [0])
  require "known-dependent-copy-no-amplification" (dependent.status == .pending .dependentInformation &&
    weights dependent.state == weights first.state && dependent.state.bindings.length == 1)
  let unknownDep := ingest first.state (event 2 [false] .external [999])
  require "unknown-dependency-preserved" (unknownDep.status == .pending .unknownDependency &&
    weights unknownDep.state == weights first.state && unknownDep.state.pending.length == 1)
  let dependentPoison := ingest initial (event 0 [true] .external [999])
  let genuine := ingest dependentPoison.state e0
  require "dependent-cannot-poison-external-binding" (dependentPoison.state.bindings.isEmpty &&
    genuine.status == .applied && weights genuine.state == [2,1,0])
  let conflict := ingest first.state (event 0 [true])
  let returned := ingest conflict.state e0
  require "conflicting-payload-does-not-replace-first-binding" (conflict.status == .pending .payloadConflict &&
    weights conflict.state == weights first.state && returned.status == .duplicate &&
    conflict.state.bindings == first.state.bindings)
  let sourceConflict := ingest first.state { e0 with sourceId := 8 }
  require "registered-source-conflict-retained" (sourceConflict.status == .pending .payloadConflict &&
    weights sourceConflict.state == weights first.state)
  let untrusted := ingest initial { e0 with sourceId := 999 }
  let laterTrusted := ingest untrusted.state e0
  require "unknown-source-cannot-self-authorize-or-bind" (untrusted.status == .pending .unknownSource &&
    untrusted.state.bindings.isEmpty && laterTrusted.status == .applied)
  let wrong := ingest initial { e0 with contextId := 41 }
  require "wrong-context-rejected-with-raw-data" (wrong.status == .pending .wrongContext &&
    wrong.state.rawJournal == [{ e0 with contextId := 41 }] && weights wrong.state == weights initial)
  let unknownEvent := ingest initial (event 999 [false])
  require "unknown-canonical-event-pending" (unknownEvent.status == .pending (.core .unknownDependency) &&
    weights unknownEvent.state == weights initial)
  let impossible := ingest initial (event 0 [false,true])
  require "zero-joint-likelihood-pending-unconsumed" (impossible.status == .pending (.core .impossibleObservation) &&
    weights impossible.state == weights initial && ledger impossible.state.evidence == [] &&
    impossible.state.evidence.records.length == 1 && impossible.state.pending.length == 1)
  let impossibleConflict := ingest impossible.state e0
  require "impossible-observation-retains-bound-payload" (impossibleConflict.status == .pending .payloadConflict &&
    weights impossibleConflict.state == weights initial)
  let history := [e0,e1,{ e0 with deliveryId := 100 },event 2 [] .derived [0],event 2 [false] .external [0]]
  let replayed := replay m adapter history
  require "snapshot-restore-canonical-replay" (restore m (snapshot replayed) == replayed &&
    replayed.rawJournal == history.reverse)
  let incremental := (ingest (replay m adapter [e0]) e1).state
  require "fixed-support-incremental-equals-replay" (incremental == replay m adapter [e0,e1])
  let fast := replayUsing m (fastStep master.prediction master.resolve (restrictedPrior master all))
    (fastStep_eq master.prediction master.resolve (restrictedPrior master all)) adapter history
  require "fast-wrapper-equals-reference-all-negative-branches" (fast == replayed)
  let states : List (State m) := [initial.evidence, first.state.evidence, second.state.evidence, impossible.state.evidence]
  let probes : List Input := [coreInput e0,coreInput e1,coreInput (event 2 [false]),
    .external 99 ⟨999,[]⟩,.external 88 ⟨0,[true]⟩,.derived (.external 0) [false]]
  require "fast-transition-differential" (states.all (fun state => probes.all (fun input =>
    fastStep master.prediction master.resolve (restrictedPrior master all) state input == step state input)))
  require "fast-mass-differential" (states.all (fun state =>
    fastBelief master.prediction master.resolve (restrictedPrior master all) state == belief state))
  let some distribution := normalize second.state.evidence | throw (IO.userError "normalization undefined")
  require "exact-normalization-positive-common-denominator" (distribution.weights == [0,1,0] &&
    distribution.weights.sum == distribution.denominator && distribution.denominator > 0)
  let zeroModel := FiniteReplay.model master.prediction master.resolve (fun _ => 0)
  let zeroState : State zeroModel := ⟨[],[]⟩
  require "zero-prior-no-invented-normalization" ((normalize zeroState).isNone &&
    fastBelief master.prediction master.resolve (fun _ => 0) zeroState == [0,0,0])
  let contextModels : Fin 2 → Model 3 3 := fun _ => m
  let system : ExperienceState contextModels :=
    ⟨fun context => empty (contextModels context) ⟨context.val,[7]⟩,[]⟩
  let routed := route system 0 { e0 with contextId := 0 }
  require "context-isolation" (belief (routed.states 1).evidence == belief (system.states 1).evidence &&
    (routed.states 1).rawJournal.isEmpty && routed.journal.length == 1)
  let oldActive : List (Fin 3) := [0]
  let newActive : List (Fin 3) := [0,1]
  let old := replay (model master oldActive) adapter [e0,e1]
  require "old-support-impossibility-not-hidden" (belief old.evidence == [2,0,0] &&
    old.pending.length == 1 && old.rawJournal.length == 2)
  match expand master oldActive newActive old with
  | .pending _ _ => throw (IO.userError "valid expansion rejected")
  | .accepted next =>
      require "expansion-fresh-master-prior-replays-old-pending" (belief next.evidence == [0,1,0] &&
        next.pending.isEmpty && next.rawJournal == old.rawJournal && ledger next.evidence == [1,0])
  match expand master newActive [1] (replay (model master newActive) adapter [e0,e1]) with
  | .accepted _ => throw (IO.userError "support removal accepted as expansion")
  | .pending kept why =>
      require "invalid-support-expansion-pending-no-mass-injection" (why == .invalidSupportExpansion &&
        belief kept.evidence == [0,1,0] && kept.operations == [.invalidSupportExpansion] && kept.rawJournal.length == 2)
  let duplicatedActive : List (Fin 3) := [0,1,1]
  require "duplicate-proposals-do-not-double-master-prior" ((List.ofFn (restrictedPrior master duplicatedActive)) == [2,1,0])
  require "feasible-evidence-order-preserves-belief" (belief (replay m adapter [e0,e1]).evidence ==
    belief (replay m adapter [e1,e0]).evidence)
  let opposite := event 0 [true]
  let orderA := replay m adapter [e0,opposite]
  let orderB := replay m adapter [opposite,e0]
  require "infeasible-conflicting-history-order-counterexample-retained" (belief orderA.evidence != belief orderB.evidence &&
    orderA.pending.length == 1 && orderB.pending.length == 1 && orderA.rawJournal.length == 2 && orderB.rawJournal.length == 2)
  let noData := replay (model master oldActive) adapter []
  match expand master oldActive newActive noData with
  | .pending _ _ => throw (IO.userError "empty-journal expansion rejected")
  | .accepted expanded =>
      require "support-expansion-is-not-new-external-evidence" (expanded.rawJournal.isEmpty &&
        belief expanded.evidence == [2,1,0] && belief noData.evidence == [2,0,0])
  let rejectedState := reject old .invalidSupportExpansion
  match expand master oldActive newActive rejectedState with
  | .pending _ _ => throw (IO.userError "valid retry rejected")
  | .accepted expanded =>
      require "operation-history-retained-through-expansion" (expanded.operations == [.invalidSupportExpansion] &&
        expanded.rawJournal == old.rawJournal && belief expanded.evidence == [0,1,0])
  require "snapshot-retains-internal-operation-history" ((restore (model master oldActive)
    (snapshot rejectedState)).operations == rejectedState.operations)
  IO.println "EXPERIENCE_TESTS_PASSED 32"

end ExperienceChecks

def main : IO Unit := ExperienceChecks.run
