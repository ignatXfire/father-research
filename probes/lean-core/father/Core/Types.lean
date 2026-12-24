import Std

namespace Father

abbrev SourceId := Nat
abbrev HypothesisId := Nat
abbrev BitSeq := List Bool

/-- Raw information that came from outside the inference process.
The `source` field is provenance, NOT time. -/
structure ExternalObservation where
  source : SourceId
  payload : BitSeq
  deriving Repr, BEq, DecidableEq

/-- A candidate explanation. The core does not attach human semantics to it. -/
structure Hypothesis where
  id : HypothesisId
  codeLength : Nat
  deriving Repr, BEq, DecidableEq

/-- Exact, unnormalised belief mass. Runtime normalisation is optional:
relative mass is sufficient for Bayesian comparison. -/
structure WeightedHypothesis where
  hypothesis : Hypothesis
  mass : Nat
  deriving Repr, BEq, DecidableEq

structure BeliefState where
  hypotheses : List WeightedHypothesis
  deriving Repr, BEq, DecidableEq

end Father
