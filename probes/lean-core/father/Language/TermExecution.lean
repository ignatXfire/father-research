import Father.Language.TermCode

namespace Father.Lambda

inductive Stop where
  | done | fuel | size
  deriving Repr, BEq, DecidableEq

structure Execution where
  term : Term
  status : Stop
  steps : Nat
  deriving Repr, BEq, DecidableEq

/-- A technical size guard is checked between reductions. A single substitution
may exceed it; the resulting residual is retained, never classified as false. -/
def runBounded : Nat → Nat → Term → Execution
  | 0,limit,t =>
    if nodes t > limit then ⟨t,.size,0⟩ else
    match step t with | none => ⟨t,.done,0⟩ | some _ => ⟨t,.fuel,0⟩
  | fuel+1,limit,t =>
    if nodes t > limit then ⟨t,.size,0⟩ else
    match step t with
    | none => ⟨t,.done,0⟩
    | some u =>
      let next := runBounded fuel limit u
      {next with steps := next.steps+1}

theorem bounded_reachable (fuel limit : Nat) (t : Term) :
    Steps t (runBounded fuel limit t).term := by
  induction fuel generalizing t with
  | zero =>
    simp only [runBounded]
    split
    · exact .refl _
    · cases step t <;> exact .refl _
  | succ fuel ih =>
    simp only [runBounded]
    split
    · exact .refl _
    · cases h : step t with
      | none => exact .refl _
      | some u => exact .cons (step_sound t u h) (ih u)

theorem bounded_done_normal (fuel limit : Nat) (t : Term)
    (completed : (runBounded fuel limit t).status = .done) :
    ∀ u, ¬ Reduct (runBounded fuel limit t).term u := by
  induction fuel generalizing t with
  | zero =>
    by_cases large : nodes t > limit
    · simp [runBounded,large] at completed
    · cases h : step t with
      | none => simpa [runBounded,large,h] using step_none_normal t h
      | some u => simp [runBounded,large,h] at completed
  | succ fuel ih =>
    by_cases large : nodes t > limit
    · simp [runBounded,large] at completed
    · cases h : step t with
      | none => simpa [runBounded,large,h] using step_none_normal t h
      | some u =>
        have done : (runBounded fuel limit u).status = .done := by
          simpa [runBounded,large,h] using completed
        simpa [runBounded,large,h] using ih u done

theorem bounded_steps_le (fuel limit : Nat) (t : Term) :
    (runBounded fuel limit t).steps ≤ fuel := by
  induction fuel generalizing t with
  | zero =>
    by_cases large : nodes t > limit
    · simp [runBounded,large]
    · cases h : step t <;> simp [runBounded,large,h]
  | succ fuel ih =>
    simp only [runBounded]
    split
    · simp
    · cases h : step t with
      | none => simp
      | some u => exact Nat.succ_le_succ (ih u)

theorem bounded_scoped (fuel limit n : Nat) (t : Term) (valid : Scoped n t) :
    Scoped n (runBounded fuel limit t).term :=
  steps_scoped (bounded_reachable fuel limit t) n valid

/-- No fixed master: each request constructs terms from smaller syntax. Truncation
is purely a finite search approximation. It does not assign probabilities. -/
def generate : Nat → Nat → Nat → List Term
  | 0,_,_ => []
  | fuel+1,scope,cap =>
    let vars := ((List.range scope).take cap).map Term.var
    let lams := (generate fuel (scope+1) cap).map Term.lam
    let smaller := generate fuel scope cap
    let initial := (vars ++ lams).take cap
    smaller.foldl (fun found f =>
      smaller.foldl (fun found a =>
        if found.length < cap then found ++ [.app f a] else found) found) initial

end Father.Lambda
