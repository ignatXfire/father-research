import Father.Experience.State

namespace Father.Experience.Support
open Evidence Deterministic

/-- A declared finite master domain, fixed before observations. This is not a
universal prior. Distinct syntactic representations remain distinct indices. -/
structure Master (n k : Nat) where
  prediction : Fin n → Fin k → BitSeq
  resolve : SourceId → Option (Fin k)
  prior : Fin n → Nat

def restrictedPrior (master : Master n k) (active : List (Fin n)) (h : Fin n) : Nat :=
  if h ∈ active then master.prior h else 0

def model (master : Master n k) (active : List (Fin n)) : Model n k :=
  FiniteReplay.model master.prediction master.resolve (restrictedPrior master active)

def isExpansion (old proposed : List (Fin n)) : Bool :=
  old.all (fun h => h ∈ proposed)

theorem retained_prior (master : Master n k) (old proposed : List (Fin n))
    (valid : isExpansion old proposed = true) (h : Fin n) (member : h ∈ old) :
    restrictedPrior master proposed h = restrictedPrior master old h := by
  have retained : h ∈ proposed := by
    have all := List.all_eq_true.mp valid
    exact of_decide_eq_true (all h member)
  simp [restrictedPrior, retained, member]

theorem inactive_zero (master : Master n k) (active : List (Fin n)) (h : Fin n)
    (absent : h ∉ active) : restrictedPrior master active h = 0 := by
  simp [restrictedPrior, absent]

theorem active_master_prior (master : Master n k) (active : List (Fin n)) (h : Fin n)
    (member : h ∈ active) : restrictedPrior master active h = master.prior h := by
  simp [restrictedPrior, member]

theorem resolver_unchanged (master : Master n k) (old proposed : List (Fin n)) :
    (model master proposed).resolve = (model master old).resolve := rfl

/-- A rejected operation is retained separately from raw external observations.
An internal proposal does not create a fabricated external event. -/
inductive ExpansionResult (master : Master n k) (old proposed : List (Fin n)) where
  | accepted (state : ContextState (model master proposed))
  | pending (state : ContextState (model master old)) (reason : OperationReason)

def reject (state : ContextState m) (reason : OperationReason) : ContextState m :=
  { state with operations := reason :: state.operations }

/-- Exact replay uses the declared master weights restricted to proposed support.
No old posterior enters the new prior or likelihood. The return type prevents
silently returning a rejected old state as if it belonged to the new model. -/
def expand (master : Master n k) (old proposed : List (Fin n))
    (state : ContextState (model master old)) : ExpansionResult master old proposed :=
  if isExpansion old proposed then
    let prior := restrictedPrior master proposed
    let initial : State (model master proposed) := ⟨[], []⟩
    if 0 < fastTotal master.prediction master.resolve prior initial then
      .accepted (rebuildUsing (model master proposed)
        (fastStep master.prediction master.resolve prior)
        (fastStep_eq master.prediction master.resolve prior) state)
    else .pending (reject state .nonpositivePrior) .nonpositivePrior
  else .pending (reject state .invalidSupportExpansion) .invalidSupportExpansion

theorem rejected_expansion_preserves_evidence (state : ContextState m) (why : OperationReason) :
    (reject state why).evidence = state.evidence := rfl

theorem rejected_expansion_preserves_journal (state : ContextState m) (why : OperationReason) :
    (reject state why).rawJournal = state.rawJournal := rfl

theorem invalid_expansion_pending (master : Master n k) (old proposed : List (Fin n))
    (state : ContextState (model master old)) (invalid : isExpansion old proposed = false) :
    expand master old proposed state =
      .pending (reject state .invalidSupportExpansion) .invalidSupportExpansion := by
  simp [expand, invalid]

theorem expansion_conserves_journal (master : Master n k) (old proposed : List (Fin n))
    (state : ContextState (model master old)) (next : ContextState (model master proposed))
    (accepted : expand master old proposed state = .accepted next) :
    next.rawJournal = state.rawJournal := by
  unfold expand at accepted
  split at accepted
  · dsimp only at accepted
    split at accepted
    · cases accepted
      exact rebuildUsing_conserves_journal _ _ _ _
    · contradiction
  · contradiction

theorem expansion_is_fresh_replay (master : Master n k) (old proposed : List (Fin n))
    (state : ContextState (model master old)) (next : ContextState (model master proposed))
    (accepted : expand master old proposed state = .accepted next) :
    next = { replay (model master proposed) state.adapter state.rawJournal.reverse with
      operations := state.operations } := by
  unfold expand at accepted
  split at accepted
  · dsimp only at accepted
    split at accepted
    · cases accepted
      exact rebuildUsing_eq _ _ _ _
    · contradiction
  · contradiction

theorem expansion_evidence_fresh_replay (master : Master n k) (old proposed : List (Fin n))
    (state : ContextState (model master old)) (next : ContextState (model master proposed))
    (accepted : expand master old proposed state = .accepted next) :
    next.evidence = (replay (model master proposed) state.adapter state.rawJournal.reverse).evidence := by
  rw [expansion_is_fresh_replay _ _ _ _ _ accepted]

theorem expansion_preserves_operations (master : Master n k) (old proposed : List (Fin n))
    (state : ContextState (model master old)) (next : ContextState (model master proposed))
    (accepted : expand master old proposed state = .accepted next) :
    next.operations = state.operations := by
  rw [expansion_is_fresh_replay _ _ _ _ _ accepted]

end Father.Experience.Support
