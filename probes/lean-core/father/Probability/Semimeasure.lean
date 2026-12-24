import Father.Language.TermCode
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat

namespace Father.Probability

/-- A mathematical predictive interface, not a claim that an arbitrary program
is total. Values describe records, not objective truth of a source. -/
structure Semimeasure where
  value : BitSeq → Rat
  nonnegative : ∀ x, 0 ≤ value x
  root_bound : value [] ≤ 1
  branching : ∀ x, value (x ++ [false]) + value (x ++ [true]) ≤ value x

theorem child_bound (q : Semimeasure) (x : BitSeq) (b : Bool) :
    q.value (x ++ [b]) ≤ q.value x := by
  have h := q.branching x
  have h0 := q.nonnegative (x ++ [false])
  have h1 := q.nonnegative (x ++ [true])
  cases b <;> grind

theorem extension_bound (q : Semimeasure) (x tail : BitSeq) :
    q.value (x ++ tail) ≤ q.value x := by
  induction tail generalizing x with
  | nil => simp
  | cons b rest ih =>
    have h := Rat.le_trans (ih (x ++ [b])) (child_bound q x b)
    simpa only [List.append_assoc,List.singleton_append] using h

theorem value_bounded (q : Semimeasure) (x : BitSeq) : q.value x ≤ 1 := by
  have h := extension_bound q [] x
  simp only [List.nil_append] at h
  exact Rat.le_trans h q.root_bound

structure Conditional where
  value : BitSeq → Bool → Rat
  nonnegative : ∀ x b, 0 ≤ value x b
  branching : ∀ x, value x false + value x true ≤ 1

def path (c : Conditional) : BitSeq → BitSeq → Rat
  | _,[] => 1
  | context,b::rest => c.value context b * path c (context ++ [b]) rest

theorem path_nonnegative (c : Conditional) (context bits : BitSeq) :
    0 ≤ path c context bits := by
  induction bits generalizing context with
  | nil => change (0 : Rat) ≤ 1; decide
  | cons b rest ih => exact Rat.mul_nonneg (c.nonnegative context b) (ih _)

theorem path_append (c : Conditional) (context a b : BitSeq) :
    path c context (a ++ b) = path c context a * path c (context ++ a) b := by
  induction a generalizing context with
  | nil => simp [path]
  | cons bit rest ih => simp [path,ih,List.append_assoc,Rat.mul_assoc]

def fromConditional (c : Conditional) : Semimeasure where
  value x := path c [] x
  nonnegative := path_nonnegative c []
  root_bound := by simp [path]
  branching x := by
    have hn := path_nonnegative c [] x
    have hb := Rat.mul_le_mul_of_nonneg_left (c.branching x) hn
    simpa [path_append,path,Rat.mul_add] using hb

def weightedValue : List (Rat × Semimeasure) → BitSeq → Rat
  | [],_ => 0
  | (w,q)::rest,x => w * q.value x + weightedValue rest x

def weightSum : List (Rat × Semimeasure) → Rat
  | [] => 0
  | (w,_)::rest => w + weightSum rest

def NonnegativeWeights (models : List (Rat × Semimeasure)) : Prop :=
  ∀ item ∈ models, 0 ≤ item.1

theorem weighted_nonnegative (models : List (Rat × Semimeasure))
    (valid : NonnegativeWeights models) (x : BitSeq) : 0 ≤ weightedValue models x := by
  induction models with
  | nil => simp [weightedValue]
  | cons item rest ih =>
    have hw := valid item (by simp)
    have ht := ih (by intro i h; exact valid i (by simp [h]))
    exact Rat.add_nonneg (Rat.mul_nonneg hw (item.2.nonnegative x)) ht

theorem weighted_branching (models : List (Rat × Semimeasure))
    (valid : NonnegativeWeights models) (x : BitSeq) :
    weightedValue models (x ++ [false]) + weightedValue models (x ++ [true]) ≤
      weightedValue models x := by
  induction models with
  | nil => change (0 : Rat) + 0 ≤ 0; grind
  | cons item rest ih =>
    have hw := valid item (by simp)
    have head := Rat.mul_le_mul_of_nonneg_left (item.2.branching x) hw
    have tail := ih (by intro i h; exact valid i (by simp [h]))
    simp only [weightedValue]
    rw [Rat.mul_add] at head
    grind

theorem weighted_upper (models : List (Rat × Semimeasure))
    (valid : NonnegativeWeights models) (x : BitSeq) : weightedValue models x ≤ weightSum models := by
  induction models with
  | nil => simp [weightedValue,weightSum]
  | cons item rest ih =>
    have hw := valid item (by simp)
    have head := Rat.mul_le_mul_of_nonneg_left (value_bounded item.2 x) hw
    have tail := ih (by intro i h; exact valid i (by simp [h]))
    simp only [weightedValue,weightSum]
    grind

def finiteMixture (models : List (Rat × Semimeasure)) (valid : NonnegativeWeights models)
    (kraft : weightSum models ≤ 1) : Semimeasure where
  value := weightedValue models
  nonnegative := weighted_nonnegative models valid
  root_bound := Rat.le_trans (weighted_upper models valid []) kraft
  branching := weighted_branching models valid

/-- Infinite nonnegative mixtures are represented by rational lower cuts, not
by a fictitious computable exact real. The premises explicitly supply all finite
approximants and their monotonicity. -/
structure IncreasingMixture where
  stage : Nat → Semimeasure
  monotone : ∀ n m, n ≤ m → ∀ x, (stage n).value x ≤ (stage m).value x

def LowerCut := Rat → Prop

def IncreasingMixture.cut (q : IncreasingMixture) (x : BitSeq) : LowerCut :=
  fun r => ∃ n, r < (q.stage n).value x

def cutAdd (a b : LowerCut) : LowerCut :=
  fun r => ∃ u v, a u ∧ b v ∧ r < u+v

theorem limit_root_bounded (q : IncreasingMixture) (r : Rat) (member : q.cut [] r) : r < 1 := by
  obtain ⟨n,hn⟩ := member
  have h := (q.stage n).root_bound
  grind

theorem limit_branching (q : IncreasingMixture) (x : BitSeq) (r : Rat)
    (member : cutAdd (q.cut (x ++ [false])) (q.cut (x ++ [true])) r) : q.cut x r := by
  obtain ⟨u,v,⟨n,hn⟩,⟨m,hm⟩,small⟩ := member
  have left := q.monotone n (max n m) (Nat.le_max_left _ _) (x ++ [false])
  have right := q.monotone m (max n m) (Nat.le_max_right _ _) (x ++ [true])
  have split := (q.stage (max n m)).branching x
  exact ⟨max n m,by grind⟩

structure Interval where
  lower : Rat
  upper : Rat
  nonnegative : 0 ≤ lower
  ordered : lower ≤ upper
  bounded : upper ≤ 1
  deriving Repr

def Interval.unknown : Interval := ⟨0,1,by decide,by decide,by decide⟩
def Interval.Contains (i : Interval) (q : Rat) : Prop := i.lower ≤ q ∧ q ≤ i.upper

theorem unknown_conservative (q : Rat) (lo : 0 ≤ q) (hi : q ≤ 1) :
    Interval.unknown.Contains q := ⟨lo,hi⟩

def Interval.mul (a b : Interval) : Interval where
  lower := a.lower*b.lower
  upper := a.upper*b.upper
  nonnegative := Rat.mul_nonneg a.nonnegative b.nonnegative
  ordered := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right a.ordered b.nonnegative)
    (Rat.mul_le_mul_of_nonneg_left b.ordered (Rat.le_trans a.nonnegative a.ordered))
  bounded := by
    have h := Rat.mul_le_mul_of_nonneg_right a.bounded (Rat.le_trans b.nonnegative b.ordered)
    simp only [Rat.one_mul] at h
    exact Rat.le_trans h b.bounded

theorem interval_product_sound (a b : Interval) (x y : Rat)
    (ax : a.Contains x) (by_ : b.Contains y) : (a.mul b).Contains (x*y) := by
  constructor
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ax.1 b.nonnegative)
      (Rat.mul_le_mul_of_nonneg_left by_.1 (Rat.le_trans a.nonnegative ax.1))
  · exact Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right ax.2 (Rat.le_trans b.nonnegative by_.1))
      (Rat.mul_le_mul_of_nonneg_left by_.2 (Rat.le_trans a.nonnegative a.ordered))

/-- Finite explored contributions plus a separately bounded unseen tail.
No renormalization over just the first N candidates is permitted. -/
theorem unseen_tail_bound (knownLow knownHigh trueKnown tail tailBudget : Rat)
    (known : knownLow ≤ trueKnown ∧ trueKnown ≤ knownHigh)
    (tailOK : 0 ≤ tail ∧ tail ≤ tailBudget) :
    knownLow ≤ trueKnown+tail ∧ trueKnown+tail ≤ knownHigh+tailBudget := by grind

theorem rat_div_le_iff {a b c : Rat} (positive : 0 < b) :
    a/b ≤ c ↔ a ≤ c*b := by
  have h := not_congr (Rat.lt_div_iff (a:=c) (b:=a) positive)
  simpa only [Rat.not_lt] using h

theorem rat_le_div_iff {a b c : Rat} (positive : 0 < c) :
    a ≤ b/c ↔ a*c ≤ b := by
  have h := not_congr (Rat.div_lt_iff (a:=b) (c:=a) positive)
  simpa only [Rat.not_lt] using h

theorem conditional_bounds (nl nu dl du n d : Rat)
    (num : 0 ≤ nl ∧ nl ≤ n ∧ n ≤ nu)
    (den : 0 < dl ∧ dl ≤ d ∧ d ≤ du) :
    nl/du ≤ n/d ∧ n/d ≤ nu/dl := by
  have dpos : 0 < d := by grind
  have upos : 0 < du := by grind
  constructor
  · apply (rat_le_div_iff dpos).2
    have enough : nl*d ≤ n*du := by
      have h := Rat.mul_le_mul_of_nonneg_left den.2.2 num.1
      have h2 := Rat.mul_le_mul_of_nonneg_right num.2.1 (by grind : 0 ≤ du)
      grind
    have h := (rat_div_le_iff upos).2 enough
    grind
  · apply (rat_div_le_iff dpos).2
    have enough : n*dl ≤ nu*d := by
      have h := Rat.mul_le_mul_of_nonneg_left den.2.1 (by grind : 0 ≤ nu)
      have h2 := Rat.mul_le_mul_of_nonneg_right num.2.2 (by grind : 0 ≤ dl)
      grind
    have h := (rat_le_div_iff den.1).2 enough
    grind

end Father.Probability
