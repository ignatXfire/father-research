import Father.Core.Types

namespace Father

/-- Finite-search approximation of a simplicity prior.
For a fixed round budget `K`, a description of length `L ≤ K` receives
mass 2^(K-L). The pool is finite and can therefore be normalised exactly.
THIS IS NOT CLAIMED TO BE exact Solomonoff induction. -/
def boundedSimplicityMass (budget codeLength : Nat) : Nat :=
  if codeLength ≤ budget then
    2 ^ (budget - codeLength)
  else
    0

@[simp] theorem simplicity_at_budget (budget : Nat) :
    boundedSimplicityMass budget budget = 1 := by
  simp [boundedSimplicityMass]

@[simp] theorem simplicity_over_budget
    (budget codeLength : Nat)
    (h : ¬ codeLength ≤ budget) :
    boundedSimplicityMass budget codeLength = 0 := by
  simp [boundedSimplicityMass, h]

end Father
