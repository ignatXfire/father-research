import Father.Experiment.Evidence

open Father Father.Evidence Father.EvidenceExperiment

private def check (name : String) (condition : Bool) : IO Unit := do
  if condition then IO.println s!"PASS {name}"
  else throw (IO.userError s!"FAIL {name}")

def main : IO Unit := do
  check "explicit initial masses" (belief initial == [30, 10, 30])
  check "first exact conditional update" (belief first.state == [18, 3, 18])
  check "second conditional update from joint model" (belief second.state == [9, 1, 9])
  let conditionalRecord : Record 4 := ⟨1, 20, ⟨1, [true]⟩, true⟩
  let ratios := List.ofFn (fun h : Fin 3 =>
    (likelihood first.state conditionalRecord h).map (fun r => (r.numerator, r.denominator)))
  check "likelihoods account for observation history"
    (ratios == [some (3, 6), some (1, 3), some (3, 6)])

  let redelivered := step first.state (external 999 0 true)
  check "redelivery has no state change" (redelivered.status == .duplicate && redelivered.state == first.state)
  let alias := step first.state (external 1000 100 true)
  check "registered alias cannot manufacture new evidence" (alias.status == .duplicate && alias.state == first.state)

  let copy := step first.state (external 30 2 true)
  check "dependent copy admitted without confidence amplification"
    (copy.status == .applied && belief copy.state == belief first.state &&
      (ledger copy.state).map Fin.val == [2, 0])
  let following := step copy.state (external 31 1 true)
  check "dependent copy does not distort later posterior" (belief following.state == [9, 1, 9])

  let parents := (List.range 100).foldl (fun p _ => Provenance.derived [p]) (.external 0)
  let derived := step first.state (.derived parents [true])
  check "100 internal derivations are not external evidence"
    (derived.status == .pending .derivedInformation && belief derived.state == belief first.state &&
      derived.state.pending.length == 1)

  let unknown := step first.state (external 40 999 true)
  check "unknown dependency is retained pending"
    (unknown.status == .pending .unknownDependency && belief unknown.state == belief first.state &&
      unknown.state.pending.head?.map Pending.input == some (external 40 999 true))
  let conflict := step first.state (external 41 0 false)
  check "conflicting source payload retained without update"
    (conflict.status == .pending .payloadConflict && belief conflict.state == belief first.state &&
      conflict.state.pending.head?.map Pending.input == some (external 41 0 false))

  let impossible := step initial (external 50 3 true)
  check "zero total likelihood retains prior belief and raw input"
    (impossible.status == .pending .impossibleObservation && belief impossible.state == belief initial &&
      ledger impossible.state == [] && impossible.state.pending.head?.map Pending.input == some (external 50 3 true))
  let changePending := step impossible.state (external 51 3 false)
  check "pending canonical payload cannot be replaced"
    (changePending.status == .pending .payloadConflict && belief changePending.state == belief initial &&
      (lookup changePending.state.records 3).map (fun r => r.observation.payload) == some [true])

  let final := sequence.foldl (fun state input => (step state input).state) initial
  check "sequential end-to-end result" (belief final == [9, 1, 9])
  check "equal hypotheses stay equal; no forced winner" (mass final 0 == mass final 2)
  check "pool shape preserved" ((belief final).length == 3)
  let laterRepeat := step final (external 1001 100 true)
  check "replay after intervening inputs is unchanged" (laterRepeat.status == .duplicate && laterRepeat.state == final)

  let zeroModel := { model with prior := fun h => if h.val = 1 then 0 else 3 }
  let zeroState : State zeroModel := ⟨[], []⟩
  let zeroNext := step zeroState (external 60 0 true)
  check "zero hypothesis mass cannot be resurrected" (belief zeroNext.state == [18, 0, 18])
  let emptyPrior := { model with prior := fun _ => 0 }
  check "all-zero initial prior is rejected" ((start emptyPrior).isNone)
  IO.println "ALL 19 EVIDENCE TESTS PASSED"
