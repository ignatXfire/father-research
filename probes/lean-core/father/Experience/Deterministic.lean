import Father.Inference.FiniteReplay

namespace Father.Experience.Deterministic
open Evidence

/-- Exact execution path for the existing finite deterministic joint model. Inactive
prior-zero hypotheses need not evaluate their trace. No new likelihood is introduced. -/
def fastMass (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) (h : Fin n) : Nat :=
  if prior h = 0 then 0
  else prior h * (if fits state.records (FiniteReplay.row prediction h) then 1 else 0)

theorem fastMass_eq (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) (h : Fin n) :
    fastMass prediction resolve prior state h = mass state h := by
  rw [FiniteReplay.deterministic_mass]
  by_cases zero : prior h = 0 <;> simp [fastMass, zero]

def fastBelief (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) : List Nat :=
  List.ofFn (fastMass prediction resolve prior state)

theorem fastBelief_eq (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) :
    fastBelief prediction resolve prior state = belief state := by
  have equal : fastMass prediction resolve prior state = mass state :=
    funext (fastMass_eq prediction resolve prior state)
  simp only [fastBelief, belief, equal]

def fastTotal (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) : Nat :=
  (fastBelief prediction resolve prior state).sum

theorem fastTotal_eq (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) :
    fastTotal prediction resolve prior state = total state := by
  simp only [fastTotal, fastBelief_eq, total]

/-- Branch-for-branch the existing atomic transition, with its candidate total
evaluated by the exact deterministic formula instead of scanning every joint row. -/
def fastStep (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) (input : Input) :
    Outcome (FiniteReplay.model prediction resolve prior) :=
  match input with
  | .derived _ _ => defer state input .derivedInformation
  | .external delivery observation =>
      match resolve observation.source with
      | none => defer state input .unknownDependency
      | some key =>
          match lookup state.records key with
          | some previous =>
              if observation.payload = previous.observation.payload then
                if previous.consumed then ⟨state, .duplicate⟩
                else defer state input .alreadyPending
              else defer state input .payloadConflict
          | none =>
              let receipt : Record k := ⟨key, delivery, observation, true⟩
              let candidate : State (FiniteReplay.model prediction resolve prior) :=
                { state with records := receipt :: state.records }
              if 0 < fastTotal prediction resolve prior candidate then ⟨candidate, .applied⟩
              else
                let registered : State (FiniteReplay.model prediction resolve prior) :=
                  { state with records := { receipt with consumed := false } :: state.records }
                defer registered input .impossibleObservation

theorem fastStep_eq (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (FiniteReplay.model prediction resolve prior)) (input : Input) :
    fastStep prediction resolve prior state input = step state input := by
  have equal : fastTotal prediction resolve prior =
      (total : State (FiniteReplay.model prediction resolve prior) → Nat) :=
    funext (fastTotal_eq prediction resolve prior)
  simp only [fastStep, step, equal]
  rfl

end Father.Experience.Deterministic
