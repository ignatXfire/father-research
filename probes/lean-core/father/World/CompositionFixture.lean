import Father.Search.Enumerate

namespace Father.CompositionFixture
open Language Search

/-- Fixture seeds/lengths and rule are frozen before the first new search run.
This is a deterministic test source, not a learned concept or a random-world claim. -/
def signal (seed length : Nat) : BitSeq :=
  (List.range length).map (fun i => ((i * i * 17 + i * seed * 13 + seed * seed) % 101) < 43)

private def hidden (input : BitSeq) : BitSeq :=
  eval (.seq .invert (.rotate 7)) input

def sample (seed length : Nat) : Transition :=
  let input := signal seed length
  ⟨input, hidden input⟩

def training : List Transition := [sample 17 11, sample 29 13]
def holdout : List Transition := [sample 43 17, sample 71 31, sample 97 1024]

inductive Partition where
  | training | holdout
  deriving BEq, DecidableEq, Repr

/-- Fail closed at the experiment boundary. A caller lying about the partition
is outside this adapter's guarantee; fixture commitments expose that possibility. -/
def trainingOnly (partition : Partition) (samples : List Transition) : Option (List Transition) :=
  match partition with
  | .training => some samples
  | .holdout => none

theorem rejects_holdout (samples : List Transition) : trainingOnly .holdout samples = none := rfl

end Father.CompositionFixture
