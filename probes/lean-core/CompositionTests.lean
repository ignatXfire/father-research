import Father.Experiment.Composition

open Father Father.Language Father.Search Father.Composition Father.Evidence
open Father.CompositionExperiment

private def check (name : String) (condition : Bool) : IO Unit := do
  if condition then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

def main : IO Unit := do
  check "all 66 original primitives fail training" (atoms.length == 66 && atoms.all
    (fun p => 0 < (score p CompositionFixture.training).residualCost))
  check "new executable structures were absent from active primitive pool"
    (!survivors.isEmpty && survivors.all (fun p => !(p ∈ atoms)))
  check "all training survivors predict every fixed holdout, including 1024 bits"
    (survivors.all (fun p => CompositionFixture.holdout.all
      (fun sample => (score p [sample]).residualCost == 0)))
  check "structural identifiers have no collisions in the declared finite space"
    ((space.map structuralId).eraseDups.length == space.length)
  check "all generated structures satisfy declared bounds" ((generate atoms (limits 12)).all
    (fun p => nodes p ≤ 3 && depth p ≤ 1 && codeLength p ≤ 12))
  check "duplicate proposals do not add hypotheses or prior mass"
    (dedup (space ++ space) == space)
  let old := replay atoms
  check "incompatible primitive context keeps two raw events pending, no uniform reset"
    (old.pending.length == 2 && ledger old == [] && belief old == belief (initial atoms))
  let state := replay space
  check "new-context replay equals direct constraints from the new declared prior"
    (belief state == directMasses space && state.pending.isEmpty && ledger state == [1,0])
  check "new candidates have positive prior before data, old posterior is not reused"
    ((belief (initial space)).all (fun m => m == 1) && total state == survivors.length)
  let duplicate := step state (.external 1000 (observed 0))
  check "repeat delivery after replay is exactly unchanged"
    (duplicate.status == .duplicate && duplicate.state == state)
  let aliasObservation : ExternalObservation := ⟨201, (observed 0).payload⟩
  let aliasResult := step state (.external 1001 aliasObservation)
  check "another source token for the same event does not amplify belief"
    (aliasResult.status == .duplicate && aliasResult.state == state)
  let derived := FiniteReplay.runInputs state
    (List.replicate 100 (.derived (.external 101) (observed 0).payload))
  check "100 internal derivations preserve belief and retain their provenance"
    (belief derived == belief state && derived.pending.length == 100)
  let one := (step (initial space) (.external 1 (observed 0))).state
  let sameCamera := step one (.external 2 (observed 1))
  check "same camera, different canonical event key is consumed separately"
    (sameCamera.status == .applied && ledger sameCamera.state == [1,0])
  let unknown := step state (.external 3 ⟨999, (observed 0).payload⟩)
  check "unregistered source rename stays pending"
    (unknown.status == .pending .unknownDependency && belief unknown.state == belief state
      && unknown.state.pending.length == 1)
  let conflictInput : Input := .external 4 ⟨201, []⟩
  let conflict := step state conflictInput
  check "conflict during replay retains both original binding and conflicting delivery"
    (conflict.status == .pending .payloadConflict && belief conflict.state == belief state
      && conflict.state.records == state.records
      && conflict.state.pending.any (fun p => p.input == conflictInput))
  let impossibleInput : Input := .external 5 ⟨101, pairPayload (inputs 0) []⟩
  let impossible := step (initial space) impossibleInput
  check "unexplained even after expansion remains pending, no epsilon or winner"
    (impossible.status == .pending .impossibleObservation
      && belief impossible.state == belief (initial space)
      && impossible.state.pending.any (fun p => p.input == impossibleInput)
      && ledger impossible.state == [])
  check "indistinguishable explanations retain multiplicity"
    (1 < survivors.length && (belief state).filter (fun m => 0 < m) == List.replicate survivors.length 1)
  check "holdout cannot enter the training adapter"
    ((CompositionFixture.trainingOnly .holdout CompositionFixture.holdout).isNone
      && (CompositionFixture.trainingOnly .training CompositionFixture.training).isSome)
  check "insufficient cost budget has no exact explanation; no fallback"
    ((generate atoms (limits 9)).all (fun p => 0 < (score p CompositionFixture.training).residualCost))
  check "proposal cap is enforced even when an explanation exists beyond it"
    ((generate atoms { limits 12 with maxProposals := 1 }).length == 1
      && (generate atoms { limits 12 with maxProposals := 1 }).all
        (fun p => 0 < (score p CompositionFixture.training).residualCost))
  let badSecond : Record 2 := ⟨1, 2, ⟨102, []⟩, true⟩
  let badRecords := badSecond :: receipts.tail
  let badReplay := FiniteReplay.replayRecords (makeModel space) badRecords
  check "infeasible full constraints have zero probability; sequential replay retains pending"
    (total (FiniteReplay.direct (makeModel space) badRecords) == 0
      && 0 < total badReplay && badReplay.pending.length == 1
      && belief badReplay == belief one)
  IO.println "ALL 21 COMPOSITION TESTS PASSED"
