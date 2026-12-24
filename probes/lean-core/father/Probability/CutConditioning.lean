import Father.Probability.CountableMixture

namespace Father.Probability

/-- Bounds for a possibly irrational value represented by its strict lower cut. -/
def CutLower (cut : LowerCut) (bound : Rat) : Prop := ∀ r, r < bound → cut r
def CutUpper (cut : LowerCut) (bound : Rat) : Prop := ∀ r, cut r → r < bound

/-- Division uses an actual numerator witness and a positive upper bound on the
denominator cut. No exact rational value of the infinite mixture is assumed. -/
def conditionedCut (numerator denominator : LowerCut) : LowerCut :=
  fun r => ∃ a b : Rat, numerator a ∧ CutUpper denominator b ∧ 0 < b ∧ r < a/b

theorem cut_bounds_order (cut : LowerCut) (lo hi : Rat)
    (lower : CutLower cut lo) (upper : CutUpper cut hi) : lo ≤ hi := by
  by_cases ok : lo ≤ hi
  · exact ok
  · have small : (lo+hi)/2 < lo := by grind
    have large : hi < (lo+hi)/2 := by grind
    have witness := upper _ (lower _ small)
    grind

theorem conditioned_cut_lower (numerator denominator : LowerCut) (nl du : Rat)
    (lower : CutLower numerator nl) (upper : CutUpper denominator du) (positive : 0 < du) :
    CutLower (conditionedCut numerator denominator) (nl/du) := by
  intro r small
  have product : r*du < nl := (Rat.lt_div_iff positive).mp small
  let a := (r*du+nl)/2
  have a_small : a < nl := by dsimp [a]; grind
  have r_small : r < a/du := by
    apply (Rat.lt_div_iff positive).mpr
    dsimp [a]; grind
  exact ⟨a,du,lower _ a_small,upper,positive,r_small⟩

theorem conditioned_cut_upper (numerator denominator : LowerCut) (nu dl : Rat)
    (upper : CutUpper numerator nu) (lower : CutLower denominator dl)
    (nu_nonnegative : 0 ≤ nu) (positive : 0 < dl) :
    CutUpper (conditionedCut numerator denominator) (nu/dl) := by
  intro r member
  obtain ⟨a,b,ha,hb,bpositive,small⟩ := member
  have numerator_bound := upper _ ha
  have denominator_bound := cut_bounds_order denominator dl b lower hb
  have target : a/b ≤ nu/dl := by
    apply (rat_div_le_iff bpositive).mpr
    have enough : a*dl ≤ nu*b := by
      have left := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt numerator_bound) (Rat.le_of_lt positive)
      have right := Rat.mul_le_mul_of_nonneg_left denominator_bound nu_nonnegative
      grind
    have divide := (rat_le_div_iff positive).mpr enough
    grind
  grind

/-- The same interval formula applies to the actual countable Q cut, provided
the claimed numerator/denominator cut bounds and positive denominator are proved.
It never silently identifies the countable sum with a rational finite pool. -/
theorem Q_conditional_interval (context : BitSeq) (bit : Bool) (nl nu dl du : Rat)
    (numLower : CutLower (Q (context++[bit])) nl)
    (numUpper : CutUpper (Q (context++[bit])) nu)
    (denLower : CutLower (Q context) dl) (denUpper : CutUpper (Q context) du)
    (positive : 0 < dl) (nonnegative : 0 ≤ nu) :
    CutLower (conditionedCut (Q (context++[bit])) (Q context)) (nl/du) ∧
    CutUpper (conditionedCut (Q (context++[bit])) (Q context)) (nu/dl) := by
  have ordered := cut_bounds_order (Q context) dl du denLower denUpper
  exact ⟨conditioned_cut_lower _ _ _ _ numLower denUpper (by grind),
    conditioned_cut_upper _ _ _ _ numUpper denLower nonnegative positive⟩

end Father.Probability
