import Father.Language.Expr

namespace Father
namespace Search

open Language

structure Transition where
  before : BitSeq
  after : BitSeq
  deriving Repr, BEq, DecidableEq

structure Scored where
  program : Expr
  descriptionCost : Nat
  residualCost : Nat
  totalCost : Nat
  deriving Repr, BEq, DecidableEq

private def hamming : BitSeq → BitSeq → Nat
  | a :: as, b :: bs => (if a == b then 0 else 1) + hamming as bs
  | [], [] => 0
  | as, bs => as.length + bs.length

private def residualCost (program : Expr) (samples : List Transition) : Nat :=
  samples.foldl
    (fun acc sample => acc + hamming (Language.eval program sample.before) sample.after)
    0

def score (program : Expr) (samples : List Transition) : Scored :=
  let d := Language.codeLength program
  let r := residualCost program samples
  ⟨program, d, r, d + r⟩

/-- Finite candidate generator. Its bounds are RESOURCE LIMITS, not ontology.
The trusted core does not claim that this finite enumerator is universal. -/
def primitiveCandidates (maxRotation : Nat) : List Expr :=
  .identity :: .invert ::
    ((List.range maxRotation).map (fun i => .rotate (i + 1)))

private def insertScored (x : Scored) : List Scored → List Scored
  | [] => [x]
  | y :: ys =>
      if x.totalCost ≤ y.totalCost then
        x :: y :: ys
      else
        y :: insertScored x ys

private def sortScored : List Scored → List Scored
  | [] => []
  | x :: xs => insertScored x (sortScored xs)

def rank (programs : List Expr) (samples : List Transition) : List Scored :=
  sortScored (programs.map (fun p => score p samples))

end Search
end Father
