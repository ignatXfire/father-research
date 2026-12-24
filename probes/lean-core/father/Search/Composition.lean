import Father.Search.Enumerate

namespace Father.Composition
open Language

deriving instance ReflBEq for Expr
deriving instance LawfulBEq for Expr

def nodes : Expr → Nat
  | .seq a b => 1 + nodes a + nodes b
  | _ => 1

def depth : Expr → Nat
  | .seq a b => 1 + max (depth a) (depth b)
  | _ => 0

/-- Canonical structural serialization, independent of display strings and scores.
Tags and delimiters distinguish constructors; decimal Nat fields end in ';'. -/
def structuralId : Expr → String
  | .identity => "i"
  | .invert => "n"
  | .rotate n => "r" ++ toString n ++ ";"
  | .xorMask bits => "x" ++ String.ofList (bits.map (fun b => if b then '1' else '0')) ++ ";"
  | .seq a b => "s(" ++ structuralId a ++ ")(" ++ structuralId b ++ ")"

def trees (atoms : List Expr) : Nat → List Expr
  | 0 => atoms
  | d + 1 =>
      let previous := trees atoms d
      atoms ++ previous.flatMap (fun a => previous.map (fun b => .seq a b))

inductive Built (atoms : List Expr) : Expr → Prop where
  | atom (member : a ∈ atoms) : Built atoms a
  | seq : Built atoms a → Built atoms b → Built atoms (.seq a b)

theorem trees_built (atoms : List Expr) (d : Nat) (p : Expr)
    (member : p ∈ trees atoms d) : Built atoms p := by
  induction d generalizing p with
  | zero => exact .atom member
  | succ d ih =>
      simp only [trees, List.mem_append, List.mem_flatMap, List.mem_map] at member
      rcases member with atom | ⟨a, ha, b, hb, rfl⟩
      · exact .atom atom
      · exact .seq (ih a ha) (ih b hb)

structure Limits where
  maxDepth : Nat
  maxNodes : Nat
  maxCost : Nat
  maxProposals : Nat
  deriving Repr, BEq

def dedup : List Expr → List Expr
  | [] => []
  | p :: ps => let rest := dedup ps; if p ∈ rest then rest else p :: rest

theorem mem_dedup (p : Expr) (ps : List Expr) : p ∈ dedup ps ↔ p ∈ ps := by
  induction ps generalizing p with
  | nil => simp [dedup]
  | cons a ps ih =>
      simp only [dedup]
      split
      · next ha =>
          rw [ih]
          constructor
          · intro hp; exact List.mem_cons_of_mem a hp
          · intro hp
            rcases List.mem_cons.mp hp with eq | hp
            · subst p; exact (ih a).mp ha
            · exact hp
      · simp only [List.mem_cons, ih]

theorem dedup_unique (ps : List Expr) : (dedup ps).Nodup := by
  induction ps with
  | nil => simp [dedup]
  | cons a ps ih =>
      simp only [dedup]
      split <;> simp_all

/-- This finite universe and its uniform prior are fixed BEFORE observing any data.
Taking a prefix bounds evaluation; generation itself is also bounded by maxDepth. -/
def generate (atoms : List Expr) (limits : Limits) : List Expr :=
  (dedup ((trees atoms limits.maxDepth).filter (fun p =>
    nodes p ≤ limits.maxNodes && depth p ≤ limits.maxDepth && codeLength p ≤ limits.maxCost))).take limits.maxProposals

theorem generate_origin (atoms : List Expr) (limits : Limits) (p : Expr)
    (member : p ∈ generate atoms limits) : Built atoms p := by
  apply trees_built atoms limits.maxDepth p
  have ht := List.mem_of_mem_take member
  have hf := (mem_dedup _ _).mp ht
  exact (List.mem_filter.mp hf).1

theorem generate_budget (atoms : List Expr) (limits : Limits) (p : Expr)
    (member : p ∈ generate atoms limits) :
    nodes p ≤ limits.maxNodes ∧ depth p ≤ limits.maxDepth ∧ codeLength p ≤ limits.maxCost := by
  have ht := List.mem_of_mem_take member
  have hf : p ∈ (trees atoms limits.maxDepth).filter (fun p =>
      nodes p ≤ limits.maxNodes && depth p ≤ limits.maxDepth && codeLength p ≤ limits.maxCost) := by
    exact (mem_dedup _ _).mp ht
  have result : (nodes p ≤ limits.maxNodes ∧ depth p ≤ limits.maxDepth) ∧ codeLength p ≤ limits.maxCost := by
    simpa using (List.mem_filter.mp hf).2
  exact ⟨result.1.1, result.1.2, result.2⟩

theorem generate_count (atoms : List Expr) (limits : Limits) :
    (generate atoms limits).length ≤ limits.maxProposals := List.length_take_le _ _

theorem generate_unique (atoms : List Expr) (limits : Limits) :
    (generate atoms limits).Nodup := by
  exact List.Nodup.sublist (List.take_sublist _ _) (dedup_unique _)

theorem eval_composition (a b : Expr) (input : BitSeq) :
    eval (.seq a b) input = eval b (eval a input) := rfl

end Father.Composition
