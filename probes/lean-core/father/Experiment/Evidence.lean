import Father.Core.EvidenceUpdate

namespace Father.EvidenceExperiment

open Evidence

/-- Four possible joint outcomes, not an independence assumption about their columns.
Coordinate 2 copies coordinate 0. Coordinate 3 is always false. -/
def world (a b : Bool) (first second : Nat) : World 3 4 where
  values coordinate :=
    if coordinate.val = 0 then [a]
    else if coordinate.val = 1 then [b]
    else if coordinate.val = 2 then [a]
    else [false]
  weight hypothesis := if hypothesis.val = 1 then second else first

def model : Model 3 4 where
  rows := [world true true 3 1, world true false 3 2,
    world false true 1 3, world false false 3 4]
  resolve source := match source with
    | 0 => some 0
    | 100 => some 0
    | 1 => some 1
    | 2 => some 2
    | 3 => some 3
    | _ => none
  prior hypothesis := if hypothesis.val = 1 then 1 else 3
  denominator := 10
  denominator_pos := by decide
  normalized := by
    intro hypothesis
    by_cases middle : hypothesis.val = 1 <;> simp [support, fits, world, middle]

def initial : State model := ⟨[], []⟩

def external (delivery source : Nat) (payload : Bool) : Input :=
  .external delivery ⟨source, [payload]⟩

def first : Outcome model := step initial (external 10 0 true)
def second : Outcome model := step first.state (external 20 1 true)

theorem initial_is_valid : start model = some initial := by rfl

/-- Distinct hypotheses 0 and 2 really remain indistinguishable, for every state. -/
theorem identical_hypotheses (state : State model) : mass state 0 = mass state 2 := by
  apply equal_hypotheses_preserved
  · rfl
  · intro row member
    simp only [model, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl

def sequence : List Input :=
  [external 10 0 true,
   external 11 100 true,
   .derived (.derived [.external 0, .derived [.external 0]]) [true],
   external 12 99 true,
   external 13 2 true,
   external 20 1 true,
   external 21 0 false,
   external 22 3 true,
   external 23 3 false,
   external 24 0 true]

private def ratioText : Option Ratio → String
  | none => "undefined: hypothesis has zero conditional support"
  | some ratio => s!"{ratio.numerator}/{ratio.denominator}"

private def printSteps : Nat → State model → List Input → IO Unit
  | _, _, [] => pure ()
  | index, before, input :: rest => do
      let result := step before input
      IO.println s!"step {index}: {repr input}"
      IO.println s!"  status={repr result.status}"
      IO.println s!"  old masses={repr (belief before)}; total={total before}"
      IO.println s!"  new masses={repr (belief result.state)}; total={total result.state}"
      IO.println s!"  normalized new masses={repr ((belief result.state).map (fun m => s!"{m}/{total result.state}"))}"
      IO.println s!"  consumed canonical sources={repr ((ledger result.state).map Fin.val)}"
      IO.println s!"  retained pending deliveries={result.state.pending.length}"
      match input, result.status with
      | .external delivery observation, .applied =>
          match model.resolve observation.source with
          | none => throw (IO.userError "Applied without a canonical source")
          | some key =>
              let receipt : Record 4 := ⟨key, delivery, observation, true⟩
              IO.println s!"  provenance={repr (Provenance.external key.val)}"
              IO.println s!"  exact conditional likelihoods={repr (List.ofFn (fun h : Fin 3 => ratioText (likelihood before receipt h)))}"
      | _, _ => IO.println "  no new likelihood factor applied"
      printSteps (index + 1) result.state rest

def run : IO Unit := do
  IO.println "FATHER — FINITE JOINT EVIDENCE / PROVENANCE / BAYES"
  IO.println "prior weights=[3, 1, 3]; common finite-model denominator=10"
  IO.println "H0 and H2 are intentionally observationally identical; both are retained."
  match start model with
  | none => throw (IO.userError "Invalid initial mass: no positive normalization")
  | some state => printSteps 1 state sequence

end Father.EvidenceExperiment
