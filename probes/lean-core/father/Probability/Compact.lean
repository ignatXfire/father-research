import Father.Probability.Streaming

namespace Father.Probability.Streaming

def endpoint : Option Nat → Rat
  | none => 0
  | some n => dyad n
def endpointProduct : Option Nat → Option Nat → Option Nat
  | some a,some b => some (a+b)
  | _,_ => none

theorem endpoint_nonnegative (x : Option Nat) : 0 ≤ endpoint x := by
  cases x with
  | none => exact Rat.le_refl
  | some n => exact dyad_nonnegative n
theorem endpoint_product (x y : Option Nat) :
    endpoint (endpointProduct x y) = endpoint x * endpoint y := by
  cases x <;> cases y <;> simp [endpointProduct,endpoint,dyad_add]

structure Span (r : Rat) where
  low : Option Nat
  high : Option Nat
  sound : endpoint low ≤ r ∧ r ≤ endpoint high

def Span.mul {r s : Rat} (a : Span r) (b : Span s) : Span (r*s) where
  low := endpointProduct a.low b.low
  high := endpointProduct a.high b.high
  sound := by
    rw [endpoint_product,endpoint_product]
    have rn : 0 ≤ r := Rat.le_trans (endpoint_nonnegative _) a.sound.1
    have sn : 0 ≤ s := Rat.le_trans (endpoint_nonnegative _) b.sound.1
    constructor
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a.sound.1 (endpoint_nonnegative _))
        (Rat.mul_le_mul_of_nonneg_left b.sound.1 rn)
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a.sound.2 sn)
        (Rat.mul_le_mul_of_nonneg_left b.sound.2 (endpoint_nonnegative _))

/-- Only bounded powers are evaluated here. A checked inequality is the
certificate; log2 merely proposes exponents and cannot bypass that check. -/
def smallEnvelope (r : Rat) : Except String (Span r) := do
  if hz : r=0 then return ⟨none,none,by simp [endpoint,hz]⟩
  if h : 0<r ∧ r≤1 then
    let estimate := r.den.log2-r.num.natAbs.log2
    let k := if r.num.natAbs*2^estimate < r.den then estimate+1 else estimate
    let j := if r.num.natAbs*2^k = r.den then k else k-1
    if certificate : dyad k ≤ r ∧ r ≤ dyad j then
      return ⟨some k,some j,certificate⟩
    else throw "dyadic certificate rejected; exact factors retained as pending"
  else throw "factor outside [0,1]; pending"

def powerEnvelope (r : Rat) (n : Nat) : Except String (Span (r^n)) := do
  if hn : n=0 then return ⟨some 0,some 0,by simp [endpoint,dyad,hn]⟩
  if hz : r=0 then
    if positive : n>0 then return ⟨none,none,by simp [endpoint,hz,power_zero n positive]⟩
    else throw "zero exponent branch mismatch; pending"
  if nonneg : 0 ≤ r then
    let block := 256
    let a ← smallEnvelope (r^block)
    let b ← smallEnvelope (r^(n%block))
    match a,b with
    | ⟨some al,some ah,asound⟩,⟨some bl,some bh,bsound⟩ =>
      return ⟨some (al*(n/block)+bl),some (ah*(n/block)+bh),
        blocked_power_bounds r n block al ah bl bh (by decide) nonneg asound bsound⟩
    | _,_ => throw "unexpected zero endpoint; pending, no invented support"
  else throw "negative factor; pending"

def weightedEnvelope (p0 p1 : Rat) (n0 n1 length : Nat) :
    Except String (Span (dyad length * mass p0 p1 n0 n1)) := do
  let a ← powerEnvelope p0 n0
  let b ← powerEnvelope p1 n1
  let w : Span (dyad length) := ⟨some length,some length,⟨Rat.le_refl,Rat.le_refl⟩⟩
  pure (w.mul (a.mul b))

end Father.Probability.Streaming
