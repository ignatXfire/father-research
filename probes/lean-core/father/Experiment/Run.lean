import Father.Core.Simplicity
import Father.Core.GoalNeutral
import Father.Core.Provenance
import Father.Search.Enumerate
import Father.World.Grid
import Father.World.Causality

namespace Father
namespace Experiment

open Search Language World

private def showScored (s : Scored) : String :=
  s!"program={repr s.program} | structure={s.descriptionCost} | residual={s.residualCost} | total={s.totalCost}"

private def printTop : Nat → List Scored → IO Unit
  | 0, _ => pure ()
  | _, [] => pure ()
  | n + 1, x :: xs => do
      IO.println (showScored x)
      printTop n xs

/-- The first reproducible falsification run.
It does NOT claim AGI. It checks that the finite search prefers a short program
that explains repeated transitions over worse alternatives. -/
def run : IO Unit := do
  IO.println "FATHER — FORMAL CORE + 32×32 RESEARCH SEED"
  IO.println ""
  IO.println "Trusted theorem-level principles are compiled with the project."
  IO.println "The search experiment is deliberately outside the trusted axiomatic core."
  IO.println ""

  let samples := World.trainingTransitions 12
  let candidates := Search.primitiveCandidates 64
  let ranked := Search.rank candidates samples

  IO.println s!"observed transitions: {samples.length}"
  IO.println s!"candidate structures: {candidates.length}"
  IO.println ""
  IO.println "TOP CANDIDATES (LOWER DESCRIPTION+RESIDUAL COST IS BETTER):"
  printTop 8 ranked
  IO.println ""

  match ranked with
  | [] => IO.println "FAIL: no candidate structures were generated."
  | best :: _ =>
      IO.println s!"best discovered program: {repr best.program}"
      IO.println s!"total cost: {best.totalCost}"

  IO.println ""
  IO.println "CAUSAL AMBIGUITY CHECK:"
  let passive := World.Causality.PairState.mk true true
  IO.println s!"passive fit X→Y: {World.Causality.passiveFits .xCausesY passive}"
  IO.println s!"passive fit Y→X: {World.Causality.passiveFits .yCausesX passive}"
  IO.println s!"after forcing X=false under X→Y: {repr (World.Causality.predictAfterForceXFalse .xCausesY passive)}"
  IO.println s!"after forcing X=false under Y→X: {repr (World.Causality.predictAfterForceXFalse .yCausesX passive)}"
  IO.println ""
  IO.println "IMPORTANT: identical passive fit does NOT justify inventing certainty."
  IO.println "Intervention supplies genuinely discriminating external information."

end Experiment
end Father
