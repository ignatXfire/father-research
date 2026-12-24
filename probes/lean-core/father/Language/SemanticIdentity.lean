import Father.Search.Composition

namespace Father.SemanticIdentity
open Language

def Equivalent (a b : Expr) : Prop := ∀ xs, eval a xs = eval b xs

theorem map_rotate (xs : BitSeq) (f : Bool → Bool) (n : Nat) :
    rotateLeft (xs.map f) n = (rotateLeft xs n).map f := by
  cases xs <;> simp [rotateLeft, List.map_append, List.map_drop, List.map_take]

theorem invert_rotate_commute (n : Nat) (xs : BitSeq) :
    eval (.seq .invert (.rotate n)) xs = eval (.seq (.rotate n) .invert) xs := by
  change rotateLeft (xs.map _) n = (rotateLeft xs n).map _
  exact map_rotate xs _ n

/-- Only this proven rewrite is recognized. Other semantic equalities remain unknown.
This labels representations; it does not remove programs or change their priors. -/
def knownRepresentative : Expr → Expr
  | .seq (.rotate n) .invert => .seq .invert (.rotate n)
  | p => p

theorem representative_sound (p : Expr) (xs : BitSeq) :
    eval p xs = eval (knownRepresentative p) xs := by
  cases p with
  | seq a b =>
      cases a <;> cases b <;> try rfl
      exact (invert_rotate_commute _ xs).symm
  | _ => rfl

theorem known_class_sound (a b : Expr)
    (same : knownRepresentative a = knownRepresentative b) : Equivalent a b := by
  intro xs
  rw [representative_sound a, representative_sound b, same]

def classMass (representative : Expr) : List (Expr × Nat) → Nat
  | [] => 0
  | (p, weight) :: rest =>
      (if knownRepresentative p = knownRepresentative representative then weight else 0) +
        classMass representative rest

theorem class_mass_cons (p : Expr) (weight : Nat) (rest : List (Expr × Nat)) :
    classMass p ((p, weight) :: rest) = weight + classMass p rest := by
  simp [classMass]

end Father.SemanticIdentity
