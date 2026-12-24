import Father.Probability.CanonicalCodes

namespace Father.Probability
open Lambda

def modelRows (programs : List Term) (stage : Nat) : List (Rat × Semimeasure) :=
  programs.map (fun p => (prior p,(programSemimeasure p).stage stage))

theorem modelRows_nonnegative (programs : List Term) (stage : Nat) :
    NonnegativeWeights (modelRows programs stage) := by
  intro item member
  obtain ⟨p,_,eq⟩ := List.mem_map.mp member
  subst item
  exact prior_nonnegative p

theorem modelRows_weight (programs : List Term) (stage : Nat) :
    weightSum (modelRows programs stage) = priorSum programs := by
  induction programs with
  | nil => rfl
  | cons p rest ih => simp only [modelRows,List.map_cons,weightSum,priorSum] at ih ⊢; rw [ih]

theorem modelRows_monotone (programs : List Term) (n m : Nat) (le : n ≤ m) (x : BitSeq) :
    weightedValue (modelRows programs n) x ≤ weightedValue (modelRows programs m) x := by
  induction programs with
  | nil => exact Rat.le_refl
  | cons p rest ih =>
    have head := Rat.mul_le_mul_of_nonneg_left ((programSemimeasure p).monotone n m le x) (prior_nonnegative p)
    simp only [modelRows,List.map_cons,weightedValue] at ih ⊢
    grind

/-- The actual selected prefix code and concrete program refiner, not an abstract
family of unverified real numbers. Every finite stage is exactly rational. -/
def mixtureStage (stage : Nat) : Semimeasure :=
  finiteMixture (modelRows (closedThrough stage) stage) (modelRows_nonnegative _ _)
    (by rw [modelRows_weight]; exact finite_kraft _ (closedThrough_distinct stage))

theorem mixtureStage_step (n : Nat) (x : BitSeq) :
    (mixtureStage n).value x ≤ (mixtureStage (n+1)).value x := by
  have old := modelRows_monotone (closedThrough n) n (n+1) (by omega) x
  cases h : closedAt n with
  | none => simpa [mixtureStage,finiteMixture,closedThrough,h] using old
  | some p =>
    have extra := Rat.mul_nonneg (prior_nonnegative p) (((programSemimeasure p).stage (n+1)).nonnegative x)
    simp only [mixtureStage,finiteMixture,closedThrough,h,modelRows,List.map_cons,weightedValue]
    simp only [modelRows] at old
    grind

theorem mixtureStage_monotone (n m : Nat) (le : n ≤ m) (x : BitSeq) :
    (mixtureStage n).value x ≤ (mixtureStage m).value x := by
  obtain ⟨extra,eq⟩ := Nat.exists_eq_add_of_le le
  subst m
  clear le
  induction extra with
  | zero => simpa using (Rat.le_refl : (mixtureStage n).value x ≤ (mixtureStage n).value x)
  | succ extra ih =>
    have next := mixtureStage_step (n+extra) x
    exact Rat.le_trans ih next

def countableProgramMixture : IncreasingMixture := ⟨mixtureStage,mixtureStage_monotone⟩
def Q (record : BitSeq) : LowerCut := countableProgramMixture.cut record

theorem Q_root_bounded (r : Rat) (member : Q [] r) : r < 1 :=
  limit_root_bounded countableProgramMixture r member

theorem Q_branching (record : BitSeq) (r : Rat)
    (member : cutAdd (Q (record ++ [false])) (Q (record ++ [true])) r) : Q record r :=
  limit_branching countableProgramMixture record r member

end Father.Probability
