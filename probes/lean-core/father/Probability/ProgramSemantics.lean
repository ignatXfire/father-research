import Father.Probability.Scoring

namespace Father.Probability
open Lambda

/-- Each context has a sequential, resumable refiner. A later precision cannot
silently overtake an earlier divergent computation and change its interpretation.
This state describes execution; its index is not an ontology of physical time. -/
structure RefinerState where
  bounds : Interval
  precision : Nat
  residual : Term
  deriving Repr

def mergeBounds (old : Interval) (proposal : Option Interval) : Interval :=
  match proposal with
  | none => old
  | some proposed => (old.intersection proposed).getD old

theorem mergeBounds_nested (old : Interval) (proposal : Option Interval) :
    old.lower ≤ (mergeBounds old proposal).lower ∧ (mergeBounds old proposal).upper ≤ old.upper := by
  cases proposal with
  | none => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | some proposed =>
    cases h : old.intersection proposed with
    | none => exact ⟨by simp [mergeBounds,h],by simp [mergeBounds,h]⟩
    | some next => simpa [mergeBounds,h] using refinement_nested old proposed next h

def initialRefiner (program : Term) (context : BitSeq) : RefinerState :=
  ⟨.unknown,0,.app program (contextData context 0)⟩

def advanceRefiner (program : Term) (context : BitSeq) (state : RefinerState) : RefinerState :=
  match step state.residual with
  | some next => {state with residual := next}
  | none =>
    ⟨mergeBounds state.bounds (interpretOutput state.residual),state.precision+1,
      .app program (contextData context (state.precision+1))⟩

theorem advanceRefiner_nested (program : Term) (context : BitSeq) (state : RefinerState) :
    state.bounds.lower ≤ (advanceRefiner program context state).bounds.lower ∧
    (advanceRefiner program context state).bounds.upper ≤ state.bounds.upper := by
  cases h : step state.residual with
  | some next =>
    have lo : state.bounds.lower ≤ state.bounds.lower := Rat.le_refl
    have hi : state.bounds.upper ≤ state.bounds.upper := Rat.le_refl
    simpa [advanceRefiner,h] using And.intro lo hi
  | none => simpa [advanceRefiner,h] using mergeBounds_nested state.bounds (interpretOutput state.residual)

def advanceMany : Nat → Term → BitSeq → RefinerState → RefinerState
  | 0,_,_,state => state
  | n+1,program,context,state => advanceMany n program context (advanceRefiner program context state)

theorem advanceMany_nested (n : Nat) (program : Term) (context : BitSeq) (state : RefinerState) :
    state.bounds.lower ≤ (advanceMany n program context state).bounds.lower ∧
    (advanceMany n program context state).bounds.upper ≤ state.bounds.upper := by
  induction n generalizing state with
  | zero => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ n ih =>
    have first := advanceRefiner_nested program context state
    have rest := ih (advanceRefiner program context state)
    exact ⟨Rat.le_trans first.1 rest.1,Rat.le_trans rest.2 first.2⟩

theorem advanceMany_add (n m : Nat) (program : Term) (context : BitSeq) (state : RefinerState) :
    advanceMany (n+m) program context state = advanceMany m program context (advanceMany n program context state) := by
  induction n generalizing state with
  | zero => simp [advanceMany]
  | succ n ih => simpa [Nat.succ_add,advanceMany] using ih (advanceRefiner program context state)

def programBounds (program : Term) (stage : Nat) (context : BitSeq) : Interval :=
  (advanceMany stage program context (initialRefiner program context)).bounds

theorem programBounds_nested (program : Term) (n m : Nat) (le : n ≤ m) (context : BitSeq) :
    (programBounds program n context).lower ≤ (programBounds program m context).lower ∧
    (programBounds program m context).upper ≤ (programBounds program n context).upper := by
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le le
  subst m
  simpa [programBounds,advanceMany_add] using
    advanceMany_nested extra program context (advanceMany n program context (initialRefiner program context))

/-- A concrete program-to-predictive-semimeasure interpretation. Arbitrary Term
output is NEVER accepted as a probability without the tuple/rational/refinement
checks in advanceRefiner. Invalid output and nontermination remain distinct
computational facts; no halting oracle or chosen point probability is used. -/
def programSemimeasure (program : Term) : IncreasingMixture :=
  refinedLimit (programBounds program) (programBounds_nested program)

theorem program_root_bound (program : Term) (r : Rat)
    (member : (programSemimeasure program).cut [] r) : r < 1 := limit_root_bounded _ r member

theorem program_branching (program : Term) (x : BitSeq) (r : Rat)
    (member : cutAdd ((programSemimeasure program).cut (x ++ [false]))
      ((programSemimeasure program).cut (x ++ [true])) r) : (programSemimeasure program).cut x r :=
  limit_branching _ x r member

theorem refiner_preserves_scope (program : Term) (context : BitSeq) (state : RefinerState)
    (programClosed : Scoped 0 program) (valid : Scoped 0 state.residual) :
    Scoped 0 (advanceRefiner program context state).residual := by
  cases h : step state.residual with
  | some next => simpa [advanceRefiner,h] using reduct_scoped (step_sound _ _ h) 0 valid
  | none => simpa [advanceRefiner,h,Scoped] using And.intro programClosed (contextData_closed context (state.precision+1))

theorem completed_precision_eventually_advances (fuel : Nat) (program : Term) (context : BitSeq)
    (state : RefinerState) (output : Term) (done : runFuel fuel state.residual = .done output) :
    ∃ steps, steps ≤ fuel+1 ∧
      (advanceMany steps program context state).precision = state.precision+1 := by
  induction fuel generalizing state with
  | zero =>
    cases h : step state.residual with
    | none => exact ⟨1,by omega,by simp [advanceMany,advanceRefiner,h]⟩
    | some next => simp [runFuel,h] at done
  | succ fuel ih =>
    cases h : step state.residual with
    | none => exact ⟨1,by omega,by simp [advanceMany,advanceRefiner,h]⟩
    | some next =>
      have childDone : runFuel fuel (advanceRefiner program context state).residual = .done output := by
        simpa [advanceRefiner,h,runFuel] using done
      obtain ⟨steps,bound,finished⟩ := ih (advanceRefiner program context state) childDone
      exact ⟨steps+1,by omega,by simpa [advanceMany,advanceRefiner,h] using finished⟩

end Father.Probability
