import Std

namespace Father
namespace World
namespace Causality

/-- Tiny causal-identifiability demonstration.
In passive observations X=Y, both directions fit perfectly.
An intervention can separate them. -/
structure PairState where
  x : Bool
  y : Bool
  deriving Repr, BEq, DecidableEq

inductive CausalModel where
  | xCausesY
  | yCausesX
  deriving Repr, BEq, DecidableEq

/-- Both models explain passive states where x=y. -/
def passiveFits (_model : CausalModel) (s : PairState) : Bool :=
  s.x == s.y

/-- Predict after externally forcing x=false while the pre-intervention state is known. -/
def predictAfterForceXFalse : CausalModel → PairState → PairState
  | .xCausesY, _ => ⟨false, false⟩
  | .yCausesX, before => ⟨false, before.y⟩

example : passiveFits .xCausesY ⟨true, true⟩ = true := by decide
example : passiveFits .yCausesX ⟨true, true⟩ = true := by decide

/-- Same passive evidence; different interventional prediction. -/
theorem intervention_can_separate_models :
    predictAfterForceXFalse .xCausesY ⟨true, true⟩ ≠
    predictAfterForceXFalse .yCausesX ⟨true, true⟩ := by
  decide

end Causality
end World
end Father
