import Father.Probability.Certificate
import Father.Probability.Streaming
import Father.Probability.Compact

namespace Father.Probability
open Lambda

theorem completed_refines (fuel : Nat) (p : Term) (context : BitSeq) (state : RefinerState)
    (output : Term) (done : runFuel fuel state.residual=.done output) :
    ∃ steps, steps≤fuel+1 ∧ (advanceMany steps p context state).bounds=mergeBounds state.bounds (interpretOutput output) := by
  induction fuel generalizing state with
  | zero =>
    cases h : step state.residual with
    | some next => simp [runFuel,h] at done
    | none =>
      have eq : state.residual=output := by simpa [runFuel,h] using done
      exact ⟨1,by omega,by simp only [advanceMany,advanceRefiner,h]; exact congrArg (fun t => mergeBounds state.bounds (interpretOutput t)) eq⟩
  | succ fuel ih =>
    cases h : step state.residual with
    | none =>
      have eq : state.residual=output := by simpa [runFuel,h] using done
      exact ⟨1,by omega,by simp only [advanceMany,advanceRefiner,h]; exact congrArg (fun t => mergeBounds state.bounds (interpretOutput t)) eq⟩
    | some next =>
      have child : runFuel fuel (advanceRefiner p context state).residual=.done output := by
        simpa [runFuel,advanceRefiner,h] using done
      obtain ⟨steps,bound,accepted⟩ := ih (advanceRefiner p context state) child
      refine ⟨steps+1,by omega,?_⟩
      simpa [advanceMany,advanceRefiner,h] using accepted

theorem merge_unknown_endpoints (checked : Interval) :
    (mergeBounds .unknown (some checked)).lower=checked.lower ∧
    (mergeBounds .unknown (some checked)).upper=checked.upper := by
  have low : max (0:Rat) checked.lower=checked.lower := by
    change (if 0≤checked.lower then checked.lower else 0)=checked.lower
    simp [checked.nonnegative]
  have high : min (1:Rat) checked.upper=checked.upper := by
    change (if 1≤checked.upper then 1 else checked.upper)=checked.upper
    split <;> have := checked.bounded <;> grind
  simp [mergeBounds,Interval.intersection,Interval.unknown,low,high,checked.ordered]

theorem endpoints_ext (a b : Interval) (low : a.lower=b.lower) (high : a.upper=b.upper) : a=b := by
  cases a; cases b; simp_all

/-- A detected exact constant reaches the SAME singleton in the ORIGINAL
sequential refiner on EVERY context. Nested refinement then fixes it forever,
including invalid or contradictory later proposals. No convergence oracle. -/
theorem uniform_exact_bounds (fuel : Nat) (p : Term) (values : List Nat) (checked : Interval)
    (found : detectUniform fuel p=some values) (typed : interpretOutput (tuple values)=some checked)
    (exactValue : checked.lower=checked.upper) (context : BitSeq) :
    programBounds p (fuel+2) context=checked := by
  obtain ⟨budget,bound,done⟩ := detectUniform_sound fuel p values found (contextData context 0)
  obtain ⟨steps,stepsBound,accepted⟩ := completed_refines budget p context (initialRefiner p context)
    (tuple values) done
  have initial : (initialRefiner p context).bounds=Interval.unknown := rfl
  have ends := merge_unknown_endpoints checked
  have low : (programBounds p steps context).lower=checked.lower := by
    simpa [programBounds,accepted,initial,typed] using ends.1
  have high : (programBounds p steps context).upper=checked.upper := by
    simpa [programBounds,accepted,initial,typed] using ends.2
  have nested := programBounds_nested p steps (fuel+2) (by omega) context
  have ordered := (programBounds p (fuel+2) context).ordered
  apply endpoints_ext <;> grind

theorem uniform_exact_Q_lower (fuel : Nat) (p : Term) (values : List Nat) (checked : Interval)
    (closed : Scoped 0 p) (found : detectUniform fuel p=some values)
    (typed : interpretOutput (tuple values)=some checked) (exactValue : checked.lower=checked.upper)
    (record : BitSeq) : CutLower (Q record) (prior p*(constantScore checked record).lower) := by
  have functions : programBounds p (fuel+2)=(fun _ => checked) := by
    funext context; exact uniform_exact_bounds fuel p values checked found typed exactValue context
  have lower := component_Q_lower p closed record (fuel+2)
  change CutLower (Q record) (prior p * path (lowerConditional (programBounds p (fuel+2))) [] record) at lower
  rw [functions,←pathInterval_lower] at lower
  exact lower

theorem uniform_envelope_Q_lower (fuel : Nat) (p : Term) (values : List Nat) (checked : Interval)
    (closed : Scoped 0 p) (found : detectUniform fuel p=some values)
    (typed : interpretOutput (tuple values)=some checked) (exactValue : checked.lower=checked.upper)
    (record : BitSeq)
    (span : Streaming.Span (Streaming.dyad (encode p).length *
      Streaming.mass checked.lower (1-checked.upper) (Streaming.zeros record) (Streaming.ones record))) :
    CutLower (Q record) (Streaming.endpoint span.low) := by
  have original := uniform_exact_Q_lower fuel p values checked closed found typed exactValue record
  have lower : Streaming.endpoint span.low ≤ prior p*(constantScore checked record).lower :=
    calc
      Streaming.endpoint span.low ≤ _ := span.sound.1
      _ = prior p*(constantScore checked record).lower := (Streaming.weighted_counts_lower p checked record).symm
  exact Q_lower_weaken record _ _ lower original

structure CountsQCertificate (p : Term) (n0 n1 : Nat) where
  low : Option Nat
  sound : ∀ record, Streaming.zeros record=n0 → Streaming.ones record=n1 →
    CutLower (Q record) (Streaming.endpoint low)

/-- The executable returns this proof-carrying object. Its record is universally
quantified, so no billion-bit Church list or giant rational is constructed. -/
def certifyCounts (fuel : Nat) (p : Term) (values : List Nat) (checked : Interval)
    (closed : Scoped 0 p) (found : detectUniform fuel p=some values)
    (typed : interpretOutput (tuple values)=some checked) (exactValue : checked.lower=checked.upper)
    (n0 n1 : Nat) : Except String (CountsQCertificate p n0 n1) := do
  let span ← Streaming.weightedEnvelope checked.lower (1-checked.upper) n0 n1 (encode p).length
  return ⟨span.low,by
    intro record hz ho
    have lower : Streaming.endpoint span.low ≤ prior p*(constantScore checked record).lower :=
      calc
        Streaming.endpoint span.low ≤ _ := span.sound.1
        _ = prior p*(constantScore checked record).lower := by rw [Streaming.weighted_counts_lower,hz,ho]
    exact Q_lower_weaken record _ _ lower (uniform_exact_Q_lower fuel p values checked closed found typed exactValue record)⟩

end Father.Probability
