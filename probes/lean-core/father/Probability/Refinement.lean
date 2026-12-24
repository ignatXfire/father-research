import Father.Probability.Kraft
import Father.Language.TermMeta

namespace Father.Probability
open Lambda

theorem rat_left_le_max (a b : Rat) : a ≤ max a b := by
  change a ≤ (if a ≤ b then b else a)
  split <;> grind
theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  change (if a ≤ b then a else b) ≤ a
  split <;> grind
theorem rat_max_le {a b c : Rat} (h : a ≤ c ∧ b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  split <;> grind
theorem rat_le_min {a b c : Rat} (h : a ≤ b ∧ a ≤ c) : a ≤ min b c := by
  change a ≤ (if b ≤ c then b else c)
  split <;> grind

def Interval.intersection (old proposed : Interval) : Option Interval :=
  let low := max old.lower proposed.lower
  let high := min old.upper proposed.upper
  if valid : low ≤ high then
    some ⟨low,high,by have := old.nonnegative; have := rat_left_le_max old.lower proposed.lower; grind,
      valid,by have := old.bounded; have := rat_min_le_left old.upper proposed.upper; grind⟩
  else none

theorem refinement_nested (old proposed next : Interval)
    (accepted : old.intersection proposed = some next) :
    old.lower ≤ next.lower ∧ next.upper ≤ old.upper := by
  simp only [Interval.intersection] at accepted
  split at accepted
  · cases accepted; exact ⟨rat_left_le_max _ _,rat_min_le_left _ _⟩
  · contradiction

theorem refinement_preserves_witness (old proposed next : Interval) (q : Rat)
    (accepted : old.intersection proposed = some next)
    (oldOK : old.Contains q) (proposedOK : proposed.Contains q) : next.Contains q := by
  simp only [Interval.intersection] at accepted
  split at accepted
  · cases accepted
    constructor
    · exact rat_max_le ⟨oldOK.1,proposedOK.1⟩
    · exact rat_le_min ⟨oldOK.2,proposedOK.2⟩
  · contradiction

/-- Lower conditional probabilities, including unresolved/termination mass.
Unknown [0,1] gives zero lower support for both children, not a refutation. -/
def lowerConditional (bounds : BitSeq → Interval) : Conditional where
  value context bit := if bit then 1-(bounds context).upper else (bounds context).lower
  nonnegative context bit := by
    have lo := (bounds context).nonnegative
    have hi := (bounds context).bounded
    cases bit <;> simp <;> grind
  branching context := by
    have h := (bounds context).ordered
    simp; grind

theorem lowerConditional_monotone (old next : BitSeq → Interval)
    (nested : ∀ x, (old x).lower ≤ (next x).lower ∧ (next x).upper ≤ (old x).upper)
    (x : BitSeq) (bit : Bool) :
    (lowerConditional old).value x bit ≤ (lowerConditional next).value x bit := by
  have h := nested x
  cases bit <;> simp [lowerConditional] <;> grind

theorem path_monotone (old next : Conditional)
    (improves : ∀ x b, old.value x b ≤ next.value x b) (context bits : BitSeq) :
    path old context bits ≤ path next context bits := by
  induction bits generalizing context with
  | nil => exact Rat.le_refl
  | cons bit rest ih =>
    exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right (improves context bit) (path_nonnegative old _ _))
      (Rat.mul_le_mul_of_nonneg_left (ih _) (next.nonnegative context bit))

/-- A program may supply rational interval refinements at unbounded indices.
These finite lower models have a semimeasure lower-cut limit even if refinement
never converges to a singleton. No effective test of totality is assumed. -/
def refinedLimit (bounds : Nat → BitSeq → Interval)
    (nested : ∀ n m, n ≤ m → ∀ x,
      (bounds n x).lower ≤ (bounds m x).lower ∧ (bounds m x).upper ≤ (bounds n x).upper) :
    IncreasingMixture where
  stage n := fromConditional (lowerConditional (bounds n))
  monotone n m le x := path_monotone _ _ (lowerConditional_monotone _ _ (nested n m le)) [] x

def natBody : Nat → Term
  | 0 => .var 0
  | n+1 => .app (.var 1) (natBody n)
def natData (n : Nat) : Term := .lam (.lam (natBody n))
def readNatBody : Term → Option Nat
  | .var 0 => some 0
  | .app (.var 1) rest => (readNatBody rest).map Nat.succ
  | _ => none
def readNat : Term → Option Nat
  | .lam (.lam body) => readNatBody body
  | _ => none

theorem natData_roundtrip (n : Nat) : readNat (natData n) = some n := by
  have body : readNatBody (natBody n) = some n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [natBody,readNatBody,ih]
  exact body

theorem natData_closed (n : Nat) : Scoped 0 (natData n) := by
  change Scoped 2 (natBody n)
  induction n with
  | zero => decide
  | succ n ih => exact ⟨by decide,ih⟩

def tupleBody : List Nat → Term
  | [] => .var 1
  | n::rest => .app (.app (.var 0) (natData n)) (tupleBody rest)
def tuple (values : List Nat) : Term := .lam (.lam (tupleBody values))
def readTupleBody : Term → Option (List Nat)
  | .var 1 => some []
  | .app (.app (.var 0) head) tail => do
    let n ← readNat head
    let rest ← readTupleBody tail
    pure (n::rest)
  | _ => none
def readTuple : Term → Option (List Nat)
  | .lam (.lam body) => readTupleBody body
  | _ => none

theorem tuple_roundtrip (ns : List Nat) : readTuple (tuple ns) = some ns := by
  change readTupleBody (tupleBody ns) = some ns
  induction ns with
  | nil => rfl
  | cons n rest ih => simp [tupleBody,readTupleBody,natData_roundtrip,ih]

theorem tuple_closed (ns : List Nat) : Scoped 0 (tuple ns) := by
  change Scoped 2 (tupleBody ns)
  induction ns with
  | nil => decide
  | cons n rest ih =>
    have closed : Scoped 2 (natData n) := by
      have h := rename_scoped (natData n) id 0 2 (by intro i h; omega) (natData_closed n)
      simpa [rename_id] using h
    exact ⟨⟨by decide,closed⟩,ih⟩

def checkedInterval (low high denominator : Nat) : Option Interval :=
  let l : Rat := (low : Rat)/(denominator : Rat)
  let u : Rat := (high : Rat)/(denominator : Rat)
  if valid : denominator > 0 ∧ 0 ≤ l ∧ l ≤ u ∧ u ≤ 1 then
    some ⟨l,u,valid.2.1,valid.2.2.1,valid.2.2.2⟩
  else none

def interpretOutput (output : Term) : Option Interval := do
  let values ← readTuple output
  match values with
  | [low,high,denominator] => checkedInterval low high denominator
  | _ => none

def rationalProgram (low high denominator : Nat) : Term := .lam (tuple [low,high,denominator])

def pairData (a b : Term) : Term := .lam (.app (.app (.var 0) a) b)
def contextData (context : BitSeq) (precision : Nat) : Term :=
  pairData (.lam (.lam (listBody context))) (natData precision)

theorem closed_weaken (term : Term) (n : Nat) (closed : Scoped 0 term) : Scoped n term := by
  have h := rename_scoped term id 0 n (by intro i h; omega) closed
  simpa [rename_id] using h

theorem contextData_closed (context : BitSeq) (precision : Nat) : Scoped 0 (contextData context precision) :=
  ⟨⟨by decide,closed_weaken _ 1 (listBody_scoped context)⟩,
    closed_weaken _ 1 (natData_closed precision)⟩

theorem rationalProgram_closed (low high denominator : Nat) :
    Scoped 0 (rationalProgram low high denominator) := by
  change Scoped 1 (tuple [low,high,denominator])
  have h := rename_scoped (tuple [low,high,denominator]) id 0 1 (by intro i h; omega)
    (tuple_closed _)
  simpa [rename_id] using h

theorem subst_fixed (term : Term) (n : Nat) (replacement : Nat → Term)
    (fixed : ∀ i, i<n → replacement i = .var i) (valid : Scoped n term) :
    subst replacement term = term := by
  induction term generalizing n replacement with
  | var i => exact fixed i valid
  | app f a ihf iha => simp [subst,ihf n replacement fixed valid.1,iha n replacement fixed valid.2]
  | lam body ih =>
    have lifted : ∀ i, i<n+1 → liftSubst replacement i = .var i := by
      intro i h
      cases i with
      | zero => rfl
      | succ i => simp [liftSubst,fixed i (by omega),rename]
    simp [subst,ih (n+1) (liftSubst replacement) lifted valid]

theorem instantiate_closed (body argument : Term) (valid : Scoped 0 body) :
    instantiate body argument = body :=
  subst_fixed body 0 (betaSubst argument) (by intro i h; omega) valid

theorem rationalProgram_step (low high denominator : Nat) (argument : Term) :
    step (.app (rationalProgram low high denominator) argument) = some (tuple [low,high,denominator]) := by
  simp [step,rationalProgram,instantiate_closed _ _ (tuple_closed _)]

end Father.Probability
