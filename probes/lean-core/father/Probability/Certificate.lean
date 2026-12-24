import Father.Probability.CutConditioning

namespace Father.Probability
open Lambda

theorem pathInterval_lower (bounds : BitSeq → Interval) (context bits : BitSeq) :
    (pathInterval bounds context bits).lower=path (lowerConditional bounds) context bits := by
  induction bits generalizing context with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [pathInterval,path,Interval.mul,Interval.bit,lowerConditional,ih]

theorem lower_conditional_upper (p : Term) (n s : Nat) (context : BitSeq) (b : Bool) :
    (lowerConditional (programBounds p n)).value context b ≤ ((programBounds p s context).bit b).upper := by
  have nested := programBounds_nested p s (max n s) (Nat.le_max_right _ _) context
  have earlier := programBounds_nested p n (max n s) (Nat.le_max_left _ _) context
  have order := (programBounds p (max n s) context).ordered
  cases b <;> simp [lowerConditional,Interval.bit] <;> grind

theorem path_bounds_upper (p : Term) (n s : Nat) (context bits : BitSeq) :
    path (lowerConditional (programBounds p n)) context bits ≤
      (pathInterval (programBounds p s) context bits).upper := by
  induction bits generalizing context with
  | nil => exact Rat.le_refl
  | cons b rest ih =>
    have left := Rat.mul_le_mul_of_nonneg_right (lower_conditional_upper p n s context b)
      (path_nonnegative (lowerConditional (programBounds p n)) (context++[b]) rest)
    have right := Rat.mul_le_mul_of_nonneg_left (ih (context++[b]))
      (Rat.le_trans ((programBounds p s context).bit b).nonnegative ((programBounds p s context).bit b).ordered)
    simp only [path,pathInterval,Interval.mul]
    grind

/-- Direct finite execution certificates for the SAME q_p cut. No arbitrary
interval cache is accepted as semantic evidence. A larger context may be
bounded by a computed front, because every stage is a semimeasure. -/
theorem program_path_upper (p : Term) (front tail : BitSeq) (stage : Nat) :
    CutUpper ((programSemimeasure p).cut (front++tail))
      (pathInterval (programBounds p stage) [] front).upper := by
  intro r member
  obtain ⟨n,small⟩ := member
  have extension := extension_bound ((programSemimeasure p).stage n) front tail
  have upper := path_bounds_upper p n stage [] front
  change r < (fromConditional (lowerConditional (programBounds p n))).value (front++tail) at small
  change path (lowerConditional (programBounds p n)) [] (front++tail) ≤
    path (lowerConditional (programBounds p n)) [] front at extension
  grind [fromConditional]

theorem program_path_lower (p : Term) (record : BitSeq) (stage : Nat) :
    CutLower ((programSemimeasure p).cut record)
      (pathInterval (programBounds p stage) [] record).lower := by
  intro r small
  refine ⟨stage,?_⟩
  change r < path (lowerConditional (programBounds p stage)) [] record
  rw [←pathInterval_lower]; exact small

structure PrefixCertificate (p : Term) (front : BitSeq) where
  bounds : Interval
  lower : CutLower ((programSemimeasure p).cut front) bounds.lower
  upper : ∀ tail, CutUpper ((programSemimeasure p).cut (front++tail)) bounds.upper

def certifyPrefix (p : Term) (front : BitSeq) (stage : Nat) : PrefixCertificate p front :=
  ⟨pathInterval (programBounds p stage) [] front,
    program_path_lower p front stage,(fun tail => program_path_upper p front tail stage)⟩

theorem closedThrough_step_member (n : Nat) (p : Term) (h : p ∈ closedThrough n) :
    p ∈ closedThrough (n+1) := by
  cases eq : closedAt n <;> simp_all [closedThrough]

theorem closedThrough_member_mono (n m : Nat) (le : n≤m) (p : Term) (h : p ∈ closedThrough n) :
    p ∈ closedThrough m := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction extra with
  | zero => simpa using h
  | succ extra ih => exact closedThrough_step_member _ _ ih

theorem weighted_member_lower (rows : List (Rat × Semimeasure)) (valid : NonnegativeWeights rows)
    (item : Rat × Semimeasure) (member : item ∈ rows) (x : BitSeq) :
    item.1 * item.2.value x ≤ weightedValue rows x := by
  induction rows with
  | nil => simp at member
  | cons head rest ih =>
    have tailValid : NonnegativeWeights rest := by intro a h; exact valid a (by simp [h])
    have tailNonnegative := weighted_nonnegative rest tailValid x
    have headNonnegative := Rat.mul_nonneg (valid head (by simp)) (head.2.nonnegative x)
    have cases_ : item=head ∨ item ∈ rest := by simpa using member
    obtain rfl | inTail := cases_
    · simp only [weightedValue]; grind
    · have bound := ih tailValid inTail
      simp only [weightedValue]; grind

/-- An arbitrary closed program's actually executed finite lower contribution
is a bound for the ORIGINAL countable Q over ALL closed lambda programs.
No membership oracle for total probabilistic programs and no first-N
normalization is used. The constructive ProgramSemantics already assigns a
lower-cut semimeasure to every term, including invalid/divergent refiners. -/
theorem component_Q_lower (p : Term) (closed : Scoped 0 p) (x : BitSeq) (stage : Nat) :
    CutLower (Q x) (prior p * ((programSemimeasure p).stage stage).value x) := by
  intro r small
  let n := max (rank (encode p)+1) stage
  have member := closedThrough_member_mono (rank (encode p)+1) n (Nat.le_max_left _ _) p
    (closedThrough_exhaustive p closed)
  have row : (prior p,(programSemimeasure p).stage n) ∈ modelRows (closedThrough n) n := by
    exact List.mem_map.mpr ⟨p,member,rfl⟩
  have lower := weighted_member_lower _ (modelRows_nonnegative _ _) _ row x
  have grows := Rat.mul_le_mul_of_nonneg_left ((programSemimeasure p).monotone stage n
    (Nat.le_max_right _ _) x) (prior_nonnegative p)
  exact ⟨n,by change r < weightedValue (modelRows (closedThrough n) n) x; grind⟩

theorem Q_upper_one (x : BitSeq) : CutUpper (Q x) 1 := by
  intro r member
  obtain ⟨n,small⟩ := member
  change r < (mixtureStage n).value x at small
  have bound := value_bounded (mixtureStage n) x
  grind

theorem Q_lower_zero (x : BitSeq) : CutLower (Q x) 0 := by
  intro r small
  refine ⟨0,?_⟩
  change r < (mixtureStage 0).value x
  have nonnegative := (mixtureStage 0).nonnegative x
  grind

theorem Q_lower_weaken (x : BitSeq) (a b : Rat) (bound : a≤b) (proof : CutLower (Q x) b) :
    CutLower (Q x) a := by
  intro r h; exact proof r (by grind)

theorem Q_lower_max (x : BitSeq) (a b : Rat) (first : CutLower (Q x) a) (second : CutLower (Q x) b) :
    CutLower (Q x) (max a b) := by
  change CutLower (Q x) (if a≤b then b else a)
  split <;> assumption

/- This is the publication contract, not a claim that a SQLite row proves itself.
The initial certificate is always [0,1]. A new lower must carry its Q proof;
older/lower updates cannot destroy a previously certified lower. -/
structure QCertificate (x : BitSeq) where
  lower : Rat
  proof : CutLower (Q x) lower

def QCertificate.initial (x : BitSeq) : QCertificate x := ⟨0,Q_lower_zero x⟩
def QCertificate.refine {x : BitSeq} (old next : QCertificate x) : QCertificate x :=
  ⟨max old.lower next.lower,Q_lower_max x _ _ old.proof next.proof⟩

theorem certificate_refine_monotone (x : BitSeq) (a b : QCertificate x) :
    a.lower ≤ (a.refine b).lower := rat_left_le_max _ _

theorem certificate_bounds (x : BitSeq) (c : QCertificate x) :
    c.lower ≤ 1 ∧ CutLower (Q x) c.lower ∧ CutUpper (Q x) 1 :=
  ⟨cut_bounds_order _ _ _ c.proof (Q_upper_one x),c.proof,Q_upper_one x⟩

end Father.Probability
