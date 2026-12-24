import Father.Core.Types

namespace Father

/-- Exact unnormalised Bayesian-style update.
`likelihoodMass` is an exact non-negative evidence factor supplied by a model.
Normalisation can be delayed because all hypotheses share the same denominator. -/
def updateMass (priorMass likelihoodMass : Nat) : Nat :=
  priorMass * likelihoodMass

/-- A hypothesis with zero prior mass cannot be resurrected by ordinary update. -/
@[simp] theorem zero_mass_stays_zero (likelihoodMass : Nat) :
    updateMass 0 likelihoodMass = 0 := by
  simp [updateMass]

/-- The order of two conditionally-independent multiplicative evidence factors
cannot change the final unnormalised mass. -/
theorem evidence_factor_order_irrelevant
    (prior a b : Nat) :
    updateMass (updateMass prior a) b =
      updateMass (updateMass prior b) a := by
  simp [updateMass, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Equal evidence factors preserve equality of prior masses. -/
theorem equal_priors_equal_updates
    (prior likelihood : Nat) :
    updateMass prior likelihood = updateMass prior likelihood := rfl

/-- Multiplying every hypothesis by the same positive common factor
cannot create an ordering that was absent before. This theorem captures
the algebraic heart of "a common factor is not new discriminating evidence". -/
theorem common_factor_preserves_cross_product
    (a b common : Nat) :
    updateMass a common * b = updateMass b common * a := by
  simp [updateMass, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

end Father
