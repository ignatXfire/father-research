import Father.Core.Types

namespace Father
namespace Language

/-- A deliberately small transformation language.
It contains no Object, Time, Geometry, Attention, Memory, Reward or Goal primitive.
The first experiment uses flat bit sequences; `rotate` is a generic permutation
of a finite sequence, not a statement that space exists. -/
inductive Expr where
  | identity
  | invert
  | rotate (amount : Nat)
  | xorMask (mask : BitSeq)
  | seq (first second : Expr)
  deriving Repr, BEq, DecidableEq

private def boolNot (b : Bool) : Bool :=
  if b then false else true

private def boolXor (a b : Bool) : Bool :=
  if a then boolNot b else b

private def xorSeq : BitSeq → BitSeq → BitSeq
  | a :: as, b :: bs => boolXor a b :: xorSeq as bs
  | _, _ => []

/-- Total generic rotation over a flat finite sequence. -/
def rotateLeft (xs : BitSeq) (amount : Nat) : BitSeq :=
  match xs with
  | [] => []
  | _ =>
      let k := amount % xs.length
      xs.drop k ++ xs.take k

def eval : Expr → BitSeq → BitSeq
  | .identity, input => input
  | .invert, input => input.map boolNot
  | .rotate amount, input => rotateLeft input amount
  | .xorMask mask, input => xorSeq input mask
  | .seq first second, input => eval second (eval first input)

/-- A transparent description-cost proxy for the finite experiment.
No hidden trainable penalty is allowed here. -/
def codeLength : Expr → Nat
  | .identity => 1
  | .invert => 2
  | .rotate amount => 2 + amount
  | .xorMask mask => 2 + mask.length
  | .seq first second => 1 + codeLength first + codeLength second

end Language
end Father
