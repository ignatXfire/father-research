import Father.Probability.Uniform

namespace Father.Probability
open Lambda

def Interval.one : Interval := ⟨1,1,by decide,Rat.le_refl,Rat.le_refl⟩

def Interval.bit (bounds : Interval) (value : Bool) : Interval :=
  if value then
    ⟨1-bounds.upper,1-bounds.lower,by have := bounds.bounded; grind,
      by have := bounds.ordered; grind,by have := bounds.nonnegative; grind⟩
  else bounds

theorem complement_contains (bounds : Interval) (p : Rat) (valid : bounds.Contains p) :
    (bounds.bit true).Contains (1-p) := by
  simp only [Interval.bit,Interval.Contains,ite_true]
  grind [Interval.Contains]

def pathInterval (bounds : BitSeq → Interval) : BitSeq → BitSeq → Interval
  | _,[] => .one
  | context,b::rest => ((bounds context).bit b).mul (pathInterval bounds (context ++ [b]) rest)

theorem pathInterval_sound (bounds : BitSeq → Interval) (model : Conditional)
    (compatible : ∀ context b, ((bounds context).bit b).Contains (model.value context b))
    (context bits : BitSeq) : (pathInterval bounds context bits).Contains (path model context bits) := by
  induction bits generalizing context with
  | nil => constructor <;> exact Rat.le_refl
  | cons b rest ih => exact interval_product_sound _ _ _ _ (compatible context b) (ih _)

def constantScore (bounds : Interval) (bits : BitSeq) : Interval :=
  pathInterval (fun _ => bounds) [] bits

def cacheScore (bounds : List Interval) : BitSeq → Interval
  | [] => .one
  | bit::rest =>
    match bounds with
    | [] => (Interval.unknown.bit bit).mul (cacheScore [] rest)
    | head::tail => (head.bit bit).mul (cacheScore tail rest)

def poolLower : List (Term × Interval) → Rat
  | [] => 0
  | (term,bounds)::rest => prior term * bounds.lower + poolLower rest
def poolUpper : List (Term × Interval) → Rat
  | [] => 0
  | (term,bounds)::rest => prior term * bounds.upper + poolUpper rest

theorem prior_nonnegative (term : Term) : 0 ≤ prior term := by
  have h := codeWeight_positive (encode term)
  unfold prior; grind

theorem pool_bounds (pool : List (Term × Interval)) :
    0 ≤ poolLower pool ∧ poolLower pool ≤ poolUpper pool ∧
      poolUpper pool ≤ priorSum (pool.map Prod.fst) := by
  induction pool with
  | nil => simp only [poolLower,poolUpper,List.map_nil,priorSum]; grind
  | cons item rest ih =>
    obtain ⟨term,bounds⟩ := item
    have w := prior_nonnegative term
    have lo := Rat.mul_nonneg w bounds.nonnegative
    have order := Rat.mul_le_mul_of_nonneg_left bounds.ordered w
    have hi := Rat.mul_le_mul_of_nonneg_left bounds.bounded w
    simp only [poolLower,poolUpper,List.map_cons,priorSum,Prod.fst]
    grind

theorem pool_with_unseen (pool : List (Term × Interval))
    (distinct : (pool.map Prod.fst).Nodup) :
    0 ≤ 1-priorSum (pool.map Prod.fst) ∧
    poolUpper pool + (1-priorSum (pool.map Prod.fst)) ≤ 1 := by
  have kraft := finite_kraft (pool.map Prod.fst) distinct
  have bounded := pool_bounds pool
  grind

theorem weighted_append (a b : List (Rat × Semimeasure)) (x : BitSeq) :
    weightedValue (a ++ b) x = weightedValue a x + weightedValue b x := by
  induction a with
  | nil => simp only [List.nil_append,weightedValue]; grind
  | cons item rest ih => simp only [List.cons_append,weightedValue,ih]; grind

theorem adding_models_monotone (old extra : List (Rat × Semimeasure))
    (valid : NonnegativeWeights extra) (x : BitSeq) :
    weightedValue old x ≤ weightedValue (old ++ extra) x := by
  have hn := weighted_nonnegative extra valid x
  rw [weighted_append]; grind

end Father.Probability
