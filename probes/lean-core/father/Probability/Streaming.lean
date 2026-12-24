import Father.Probability.Scoring

namespace Father.Probability.Streaming

theorem power_add (r : Rat) (a b : Nat) : r^(a+b) = r^a*r^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [show a+(b+1)=(a+b)+1 by omega,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]
theorem power_mul (r : Rat) (a b : Nat) : r^(a*b) = (r^a)^b := by
  induction b with
  | zero => simp
  | succ b ih => simp [Nat.mul_succ,power_add,ih,Rat.pow_succ]
theorem power_zero (n : Nat) (h : n>0) : (0:Rat)^n=0 := by
  cases n with
  | zero => omega
  | succ n => simp [Rat.pow_succ]
theorem power_one (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Rat.pow_succ,ih]

/-- Sufficient statistics only for a certified constant conditional program.
They are not a substitute context for a general program. -/
def zeros : BitSeq → Nat
  | [] => 0
  | false::xs => zeros xs + 1
  | true::xs => zeros xs
def ones : BitSeq → Nat
  | [] => 0
  | false::xs => ones xs
  | true::xs => ones xs + 1

theorem counts_length (xs : BitSeq) : zeros xs + ones xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [zeros,ones] <;> omega

theorem zeros_append (xs ys : BitSeq) : zeros (xs ++ ys) = zeros xs + zeros ys := by
  induction xs with
  | nil => simp [zeros]
  | cons b xs ih => cases b <;> simp [zeros,ih,Nat.add_comm,Nat.add_left_comm]
theorem ones_append (xs ys : BitSeq) : ones (xs ++ ys) = ones xs + ones ys := by
  induction xs with
  | nil => simp [ones]
  | cons b xs ih => cases b <;> simp [ones,ih,Nat.add_comm,Nat.add_left_comm]

def mass (p0 p1 : Rat) (n0 n1 : Nat) : Rat := p0^n0 * p1^n1

theorem mass_append (p0 p1 : Rat) (a0 a1 b0 b1 : Nat) :
    mass p0 p1 (a0+b0) (a1+b1) = mass p0 p1 a0 a1 * mass p0 p1 b0 b1 := by
  simp [mass,power_add]; grind

theorem constant_path_counts (p0 p1 : Rat) (xs : BitSeq) :
    (List.map (fun b => if b then p1 else p0) xs).prod = mass p0 p1 (zeros xs) (ones xs) := by
  induction xs with
  | nil => simp [mass,zeros,ones]
  | cons b xs ih => cases b <;> simp [zeros,ones,mass,Rat.pow_succ] at * <;> grind

theorem constantScore_lower (i : Interval) (xs : BitSeq) :
    (constantScore i xs).lower = mass i.lower (1-i.upper) (zeros xs) (ones xs) := by
  have general : ∀ context, (pathInterval (fun _ => i) context xs).lower =
      mass i.lower (1-i.upper) (zeros xs) (ones xs) := by
    induction xs with
    | nil => intro context; simp [pathInterval,Interval.one,mass,zeros,ones]
    | cons b xs ih =>
      intro context
      cases b <;> simp [pathInterval,Interval.mul,Interval.bit,ih,mass,zeros,ones,Rat.pow_succ] <;> grind
  exact general []

theorem constantScore_upper (i : Interval) (xs : BitSeq) :
    (constantScore i xs).upper = mass i.upper (1-i.lower) (zeros xs) (ones xs) := by
  have general : ∀ context, (pathInterval (fun _ => i) context xs).upper =
      mass i.upper (1-i.lower) (zeros xs) (ones xs) := by
    induction xs with
    | nil => intro context; simp [pathInterval,Interval.one,mass,zeros,ones]
    | cons b xs ih =>
      intro context
      cases b <;> simp [pathInterval,Interval.mul,Interval.bit,ih,mass,zeros,ones,Rat.pow_succ] <;> grind
  exact general []

/-- A compact exact number; its exponent is never expanded in the IPC. -/
def dyad (n : Nat) : Rat := (1/2 : Rat)^n
theorem dyad_add (a b : Nat) : dyad (a+b) = dyad a * dyad b := by simp [dyad,power_add]
theorem dyad_mul (a b : Nat) : dyad (a*b) = (dyad a)^b := by simp [dyad,power_mul]
theorem dyad_nonnegative (n : Nat) : 0 ≤ dyad n := by
  have half : (0:Rat) ≤ (1/2:Rat) := by grind
  exact Rat.pow_nonneg half
theorem dyad_positive (n : Nat) : 0 < dyad n := by
  have half : (0:Rat) < (1/2:Rat) := by grind
  exact Rat.pow_pos half

theorem codeWeight_dyad (code : BitSeq) : codeWeight code = dyad code.length := by
  induction code with
  | nil => simp [codeWeight,dyad]
  | cons b xs ih => simp only [codeWeight,List.length_cons,dyad,Rat.pow_succ] at *; grind

theorem weighted_counts_lower (p : Lambda.Term) (i : Interval) (xs : BitSeq) :
    prior p * (constantScore i xs).lower =
      dyad (Lambda.encode p).length * mass i.lower (1-i.upper) (zeros xs) (ones xs) := by
  rw [constantScore_lower]; unfold prior; rw [codeWeight_dyad]
theorem weighted_counts_upper (p : Lambda.Term) (i : Interval) (xs : BitSeq) :
    prior p * (constantScore i xs).upper =
      dyad (Lambda.encode p).length * mass i.upper (1-i.lower) (zeros xs) (ones xs) := by
  rw [constantScore_upper]; unfold prior; rw [codeWeight_dyad]

theorem pow_le_pow_nonnegative (a b : Rat) (n : Nat) (h0 : 0 ≤ a) (h : a ≤ b) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have hn := Rat.pow_nonneg (n:=n) h0
    have hb : 0 ≤ b := Rat.le_trans h0 h
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih h0)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg hb))

theorem dyad_antitone (a b : Nat) (h : a≤b) : dyad b ≤ dyad a := by
  have le_one : dyad (b-a) ≤ 1 := by
    have half : (0:Rat)≤(1/2:Rat) := by grind
    have bounded : (1/2:Rat)≤1 := by grind
    simpa [dyad,power_one] using pow_le_pow_nonnegative (1/2) 1 (b-a) half bounded
  have expand : b=a+(b-a) := by omega
  rw [expand,dyad_add]
  have result := Rat.mul_le_mul_of_nonneg_left le_one (dyad_nonnegative a)
  simpa using result

/-- Small-block bounds compose without materializing a billion-bit denominator. -/
theorem blocked_power_bounds (r : Rat) (n block a b c d : Nat)
    (positive : 0 < block) (nonneg : 0 ≤ r)
    (whole : dyad a ≤ r^block ∧ r^block ≤ dyad b)
    (rest : dyad c ≤ r^(n%block) ∧ r^(n%block) ≤ dyad d) :
    dyad (a*(n/block)+c) ≤ r^n ∧ r^n ≤ dyad (b*(n/block)+d) := by
  have decomp : n = block*(n/block)+n%block := (Nat.div_add_mod n block).symm
  have identity : r^n = (r^block)^(n/block) * r^(n%block) := by
    calc
      r^n = r^(block*(n/block)+n%block) := congrArg (fun k => r^k) decomp
      _ = (r^block)^(n/block) * r^(n%block) := by rw [power_add,power_mul]
  rw [identity,dyad_add,dyad_add,dyad_mul,dyad_mul]
  have left := pow_le_pow_nonnegative _ _ (n/block) (dyad_nonnegative a) whole.1
  have right := pow_le_pow_nonnegative _ _ (n/block) (Rat.pow_nonneg nonneg) whole.2
  constructor
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right left (dyad_nonnegative c))
      (Rat.mul_le_mul_of_nonneg_left rest.1 (Rat.pow_nonneg (Rat.pow_nonneg nonneg)))
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right right (Rat.pow_nonneg nonneg))
      (Rat.mul_le_mul_of_nonneg_left rest.2 (Rat.pow_nonneg (dyad_nonnegative b)))

theorem mass_zero (p0 p1 : Rat) (n0 n1 : Nat) (h : p0=0 ∧ n0>0 ∨ p1=0 ∧ n1>0) :
    mass p0 p1 n0 n1 = 0 := by
  rcases h with h | h
  · simp [mass,h.1,power_zero n0 h.2]
  · simp [mass,h.1,power_zero n1 h.2]

/-- Delivery cursor processing, not multiplication by a previously used record. -/
def accept (cursor key n0 n1 add0 add1 : Nat) : Nat × Nat × Nat :=
  if key > cursor then (key,n0+add0,n1+add1) else (cursor,n0,n1)
theorem accept_duplicate (key n0 n1 add0 add1 : Nat) :
    accept key key n0 n1 add0 add1 = (key,n0,n1) := by simp [accept]
theorem accept_idempotent (cursor key n0 n1 add0 add1 : Nat) :
    let first := accept cursor key n0 n1 add0 add1
    accept first.1 key first.2.1 first.2.2 add0 add1 = first := by
  simp only [accept]; split <;> simp_all

end Father.Probability.Streaming
