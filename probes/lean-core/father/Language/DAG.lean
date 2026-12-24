import Father.Search.Composition

namespace Father.DAG
open Language

inductive Atom where
  | identity | invert | rotate (n : Nat) | xorMask (bits : BitSeq)
  deriving Repr, BEq, DecidableEq
deriving instance ReflBEq, LawfulBEq for Atom

def Atom.expr : Atom → Expr
  | .identity => .identity
  | .invert => .invert
  | .rotate n => .rotate n
  | .xorMask bits => .xorMask bits

/-- A node can refer only to earlier definitions. No arbitrary Expr is hidden in an atom. -/
inductive Node (n : Nat) where
  | atom (a : Atom)
  | seq (first second : Fin n)

inductive Graph : Nat → Type where
  | empty : Graph 0
  | snoc (previous : Graph n) (node : Node n) : Graph (n+1)

def expandNode (node : Node n) (env : Fin n → Expr) : Expr :=
  match node with
  | .atom a => a.expr
  | .seq a b => .seq (env a) (env b)

def evalNode (node : Node n) (env : Fin n → BitSeq → BitSeq) (input : BitSeq) : BitSeq :=
  match node with
  | .atom a => eval a.expr input
  | .seq a b => env b (env a input)

def expand : Graph n → Fin n → Expr
  | .empty, key => Fin.elim0 key
  | @Graph.snoc m previous node, key =>
      if earlier : key.val < m then expand previous ⟨key.val, earlier⟩
      else expandNode node (expand previous)

/-- Evaluation follows graph references directly, without expanding the AST.
There is no memoization across distinct inputs. -/
def evaluate : Graph n → Fin n → BitSeq → BitSeq
  | .empty, key, _ => Fin.elim0 key
  | @Graph.snoc m previous node, key, input =>
      if earlier : key.val < m then evaluate previous ⟨key.val, earlier⟩ input
      else evalNode node (evaluate previous) input

theorem evaluate_expand (graph : Graph n) (key : Fin n) (input : BitSeq) :
    evaluate graph key input = eval (expand graph key) input := by
  induction graph generalizing input with
  | empty => exact Fin.elim0 key
  | @snoc m previous node ih =>
      simp only [evaluate, expand]
      split
      · exact ih _ _
      · cases node with
        | atom a => rfl
        | seq a b => simp [evalNode, expandNode, eval, ih]

inductive RawNode where
  | atom (a : Atom)
  | seq (first second : Nat)
  deriving Repr, BEq, DecidableEq
deriving instance ReflBEq, LawfulBEq for RawNode

structure Packed where
  size : Nat
  graph : Graph size

def validateFrom (graph : Graph n) : List RawNode → Option Packed
  | [] => some ⟨n, graph⟩
  | .atom a :: rest => validateFrom (.snoc graph (.atom a)) rest
  | .seq a b :: rest =>
      if ha : a < n then
        if hb : b < n then validateFrom (.snoc graph (.seq ⟨a,ha⟩ ⟨b,hb⟩)) rest
        else none
      else none

def validate (nodes : List RawNode) : Option Packed := validateFrom .empty nodes

structure Certified (program : Expr) where
  packed : Packed
  root : Fin packed.size
  expands : expand packed.graph root = program

/-- Untrusted import/compiler output is checked before obtaining an executable certificate. -/
def certify (nodes : List RawNode) (root : Nat) (program : Expr) : Option (Certified program) := do
  let packed ← validate nodes
  if hr : root < packed.size then
    let key : Fin packed.size := ⟨root,hr⟩
    if same : expand packed.graph key = program then pure ⟨packed,key,same⟩ else none
  else none

theorem certified_correct (certificate : Certified program) (input : BitSeq) :
    evaluate certificate.packed.graph certificate.root input = eval program input := by
  rw [evaluate_expand, certificate.expands]

def intern (nodes : List RawNode) (node : RawNode) : List RawNode × Nat :=
  match nodes.findIdx? (fun old => old == node) with
  | some index => (nodes, index)
  | none => (nodes ++ [node], nodes.length)

def compile (nodes : List RawNode) : Expr → List RawNode × Nat
  | .identity => intern nodes (.atom .identity)
  | .invert => intern nodes (.atom .invert)
  | .rotate n => intern nodes (.atom (.rotate n))
  | .xorMask bits => intern nodes (.atom (.xorMask bits))
  | .seq a b =>
      let (nodes,a) := compile nodes a
      let (nodes,b) := compile nodes b
      intern nodes (.seq a b)

def compileMany (programs : List Expr) : List RawNode × List Nat :=
  programs.foldl (fun (nodes,roots) p =>
    let (nodes,root) := compile nodes p
    (nodes,roots ++ [root])) ([],[])

def references (nodes : List RawNode) (roots : List Nat) : Nat :=
  roots.length + (nodes.map (fun node => match node with | .seq _ _ => 2 | .atom _ => 0)).sum

end Father.DAG
