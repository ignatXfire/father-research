import Father.Core.Types

namespace Father

/-- The epistemic core knows possible actions but contains no built-in preference. -/
inductive SwitchAction where
  | turnOn
  | turnOff
  deriving Repr, BEq, DecidableEq

abbrev Policy := BeliefState → SwitchAction

def alwaysOn : Policy := fun _ => .turnOn
def alwaysOff : Policy := fun _ => .turnOff

/-- THE SAME belief state is compatible with opposite actions.
Therefore belief alone does not logically determine preference. -/
theorem belief_does_not_determine_unique_action (belief : BeliefState) :
    alwaysOn belief ≠ alwaysOff belief := by
  simp [alwaysOn, alwaysOff]

end Father
