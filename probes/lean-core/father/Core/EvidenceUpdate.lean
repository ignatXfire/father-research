import Father.Core.Provenance
import Father.Core.Update

namespace Father.Evidence

/-- A row of a finite joint model, with exact nonnegative weights per hypothesis. -/
structure World (n k : Nat) where
  values : Fin k → BitSeq
  weight : Fin n → Nat

inductive Input where
  | external (delivery : Nat) (observation : ExternalObservation)
  | derived (parents : Provenance) (payload : BitSeq)
  deriving Repr, BEq

/-- Canonical identity is distinct from transport identity and the presented source. -/
structure Record (k : Nat) where
  key : Fin k
  delivery : Nat
  observation : ExternalObservation
  consumed : Bool
  deriving Repr, BEq, DecidableEq

def allows (record : Record k) (world : World n k) : Bool :=
  !record.consumed || world.values record.key == record.observation.payload

def fits (records : List (Record k)) (world : World n k) : Bool :=
  records.all (fun record => allows record world)

theorem fits_cons (record : Record k) (records : List (Record k)) (world : World n k) :
    fits (record :: records) world = (allows record world && fits records world) := rfl

def support : List (World n k) → List (Record k) → Fin n → Nat
  | [], _, _ => 0
  | world :: rest, records, h =>
      (if fits records world then world.weight h else 0) + support rest records h

/-- A normalized finite probability model; canonicalization is explicit model input.
The table models dependence jointly, rather than trusting a caller's independence flag. -/
structure Model (n k : Nat) where
  rows : List (World n k)
  resolve : SourceId → Option (Fin k)
  prior : Fin n → Nat
  denominator : Nat
  denominator_pos : 0 < denominator
  normalized : ∀ h, support rows [] h = denominator

inductive PendingReason where
  | derivedInformation
  | unknownDependency
  | payloadConflict
  | impossibleObservation
  | alreadyPending
  deriving Repr, BEq, DecidableEq

structure Pending where
  input : Input
  reason : PendingReason
  deriving Repr, BEq

/-- Both the consumed ledger and belief are views of this single immutable registry. -/
structure State (model : Model n k) where
  records : List (Record k) := []
  pending : List Pending := []
  deriving Repr, BEq

def mass {model : Model n k} (state : State model) (h : Fin n) : Nat :=
  model.prior h * support model.rows state.records h

def belief {model : Model n k} (state : State model) : List Nat :=
  List.ofFn (mass state)

def total {model : Model n k} (state : State model) : Nat :=
  (belief state).sum

def ledger {model : Model n k} (state : State model) : List (Fin k) :=
  (state.records.filter (fun record => record.consumed)).map (fun record => record.key)

def start (model : Model n k) : Option (State model) :=
  let empty : State model := ⟨[], []⟩
  if 0 < total empty then some empty else none

def lookup : List (Record k) → Fin k → Option (Record k)
  | [], _ => none
  | record :: rest, key => if record.key = key then some record else lookup rest key

inductive Status where
  | applied
  | duplicate
  | pending (reason : PendingReason)
  deriving Repr, BEq, DecidableEq

structure Outcome (model : Model n k) where
  state : State model
  status : Status
  deriving Repr, BEq

def defer {model : Model n k} (state : State model) (input : Input)
    (reason : PendingReason) : Outcome model :=
  ⟨{ state with pending := ⟨input, reason⟩ :: state.pending }, .pending reason⟩

/-- One pure transition. No separately writable mass vector can diverge from the ledger.
A pending canonical observation binds its payload too; later conflicts cannot replace it. -/
def step {model : Model n k} (state : State model) (input : Input) : Outcome model :=
  match input with
  | .derived _ _ => defer state input .derivedInformation
  | .external delivery observation =>
      match model.resolve observation.source with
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
              let candidate : State model := { state with records := receipt :: state.records }
              if 0 < total candidate then ⟨candidate, .applied⟩
              else
                let registered : State model :=
                  { state with records := { receipt with consumed := false } :: state.records }
                defer registered input .impossibleObservation

theorem belief_shape {model : Model n k} (state : State model) :
    (belief state).length = n := by
  simp [belief]

theorem initial_mass (model : Model n k) (h : Fin n) :
    mass (⟨[], []⟩ : State model) h = model.prior h * model.denominator := by
  simp [mass, model.normalized]

theorem support_restrict (rows : List (World n k)) (records : List (Record k))
    (record : Record k) (h : Fin n) :
    support rows (record :: records) h ≤ support rows records h := by
  induction rows with
  | nil => simp [support]
  | cons world rest ih =>
      simp only [support, fits_cons]
      by_cases ha : allows record world = true <;>
        by_cases hf : fits records world = true <;> simp [ha, hf] <;> omega

theorem unconsumed_support (rows : List (World n k)) (records : List (Record k))
    (record : Record k) (hc : record.consumed = false) (h : Fin n) :
    support rows (record :: records) h = support rows records h := by
  induction rows with
  | nil => rfl
  | cons world rest ih => simp [support, fits, allows, hc, ih]

/-- Exact conditional likelihood as a fraction, without rounding or integer division. -/
structure Ratio where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator
  deriving Repr

def likelihood {model : Model n k} (state : State model) (record : Record k)
    (h : Fin n) : Option Ratio :=
  let old := support model.rows state.records h
  if positive : 0 < old then
    some ⟨support model.rows (record :: state.records) h, old, positive⟩
  else none

theorem likelihood_bounded {model : Model n k} (state : State model)
    (record : Record k) (h : Fin n) (ratio : Ratio)
    (given : likelihood state record h = some ratio) :
    ratio.numerator ≤ ratio.denominator := by
  dsimp only [likelihood] at given
  split at given
  · cases given
    exact support_restrict _ _ _ _
  · contradiction

/-- Cross multiplication is exact sequential Bayes: new/old = joint-new/joint-old.
The zero-support case is covered separately rather than assigning an invented ratio. -/
theorem conditional_update_identity {model : Model n k} (state : State model)
    (record : Record k) (h : Fin n) :
    mass ({ state with records := record :: state.records } : State model) h *
        support model.rows state.records h =
      mass state h * support model.rows (record :: state.records) h := by
  simp [mass, Nat.mul_comm, Nat.mul_left_comm]

theorem inserted_zero_stays_zero {model : Model n k} (state : State model)
    (record : Record k) (h : Fin n) (zero : mass state h = 0) :
    mass ({ state with records := record :: state.records } : State model) h = 0 := by
  have smaller := support_restrict model.rows state.records record h
  simp only [mass, Nat.mul_eq_zero] at zero ⊢
  rcases zero with hp | hs
  · exact Or.inl hp
  · exact Or.inr (by omega)

theorem defer_preserves_mass {model : Model n k} (state : State model)
    (input : Input) (reason : PendingReason) (h : Fin n) :
    mass (defer state input reason).state h = mass state h := rfl

theorem defer_preserves_total {model : Model n k} (state : State model)
    (input : Input) (reason : PendingReason) :
    total (defer state input reason).state = total state := rfl

theorem defer_retains_input {model : Model n k} (state : State model)
    (input : Input) (reason : PendingReason) :
    ⟨input, reason⟩ ∈ (defer state input reason).state.pending := by
  simp [defer]

theorem derived_no_amplification {model : Model n k} (state : State model)
    (parents : Provenance) (payload : BitSeq) (h : Fin n) :
    mass (step state (.derived parents payload)).state h = mass state h := rfl

theorem duplicate_unchanged {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k) (previous : Record k)
    (resolved : model.resolve observation.source = some key)
    (found : lookup state.records key = some previous)
    (same : observation.payload = previous.observation.payload)
    (consumed : previous.consumed = true) :
    step state (.external delivery observation) = ⟨state, .duplicate⟩ := by
  simp [step, resolved, found, same, consumed]

theorem successful_replay_unchanged {model : Model n k} (state : State model)
    (delivery repeatedDelivery : Nat) (observation : ExternalObservation) (key : Fin k)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (possible : 0 < total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model)) :
    let next := (step state (.external delivery observation)).state
    step next (.external repeatedDelivery observation) = ⟨next, .duplicate⟩ := by
  simp [step, resolved, fresh, possible, lookup]

theorem applied_transaction {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (possible : 0 < total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model)) :
    step state (.external delivery observation) =
      ⟨{ state with records := ⟨key, delivery, observation, true⟩ :: state.records }, .applied⟩ := by
  simp [step, resolved, fresh, possible]

theorem applied_ledger {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (possible : 0 < total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model)) :
    ledger (step state (.external delivery observation)).state = key :: ledger state := by
  rw [applied_transaction state delivery observation key resolved fresh possible]
  simp [ledger]

/-- The actual Applied branch, not just a candidate vector, obeys conditional Bayes. -/
theorem applied_bayes_identity {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k) (h : Fin n)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (possible : 0 < total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model)) :
    mass (step state (.external delivery observation)).state h *
        support model.rows state.records h =
      mass state h * support model.rows
        ((⟨key, delivery, observation, true⟩ : Record k) :: state.records) h := by
  rw [applied_transaction state delivery observation key resolved fresh possible]
  exact conditional_update_identity state _ h

theorem applied_ratio_identity {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k) (h : Fin n)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (possible : 0 < total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model))
    (ratio : Ratio)
    (given : likelihood state (⟨key, delivery, observation, true⟩ : Record k) h = some ratio) :
    mass (step state (.external delivery observation)).state h * ratio.denominator =
      mass state h * ratio.numerator := by
  dsimp only [likelihood] at given
  split at given
  · cases given
    exact applied_bayes_identity state delivery observation key h resolved fresh possible
  · contradiction

theorem impossible_transaction {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (impossible : total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model) = 0) :
    step state (.external delivery observation) =
      defer ({ state with records := ⟨key, delivery, observation, false⟩ :: state.records } : State model)
        (.external delivery observation) .impossibleObservation := by
  simp [step, resolved, fresh, impossible]

theorem unconsumed_belief {model : Model n k} (state : State model)
    (record : Record k) (hc : record.consumed = false) :
    belief ({ state with records := record :: state.records } : State model) = belief state := by
  have functions : mass ({ state with records := record :: state.records } : State model) =
      mass state := by
    funext h
    simp only [mass]
    rw [unconsumed_support _ _ _ hc]
  simp only [belief, functions]

theorem impossible_preserves_belief {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (impossible : total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model) = 0) :
    belief (step state (.external delivery observation)).state = belief state := by
  rw [impossible_transaction state delivery observation key resolved fresh impossible]
  exact unconsumed_belief state _ rfl

theorem impossible_retains_information {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k)
    (resolved : model.resolve observation.source = some key)
    (fresh : lookup state.records key = none)
    (impossible : total ({ state with records :=
      (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model) = 0) :
    ⟨.external delivery observation, .impossibleObservation⟩ ∈
      (step state (.external delivery observation)).state.pending := by
  rw [impossible_transaction state delivery observation key resolved fresh impossible]
  exact defer_retains_input _ _ _

theorem unknown_dependency_preserves_belief {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation)
    (unknown : model.resolve observation.source = none) :
    belief (step state (.external delivery observation)).state = belief state := by
  simp only [step, unknown]
  rfl

theorem conflict_preserves_belief {model : Model n k} (state : State model)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k) (previous : Record k)
    (resolved : model.resolve observation.source = some key)
    (found : lookup state.records key = some previous)
    (different : observation.payload ≠ previous.observation.payload) :
    belief (step state (.external delivery observation)).state = belief state := by
  simp only [step, resolved, found]
  split
  · contradiction
  · rfl

/-- Registration is append-only, and only a previously unregistered canonical key is added. -/
theorem step_record_effects {model : Model n k} (state : State model) (input : Input) :
    (step state input).state.records = state.records ∨
      ∃ record, (step state input).state.records = record :: state.records ∧
        lookup state.records record.key = none := by
  cases input with
  | derived parents payload => exact Or.inl rfl
  | external delivery observation =>
      cases resolved : model.resolve observation.source with
      | none => exact Or.inl (by simp [step, resolved, defer])
      | some key =>
          cases found : lookup state.records key with
          | some previous =>
              by_cases same : observation.payload = previous.observation.payload
              · by_cases used : previous.consumed = true
                · exact Or.inl (by simp [step, resolved, found, same, used])
                · exact Or.inl (by simp [step, resolved, found, same, used, defer])
              · exact Or.inl (by simp [step, resolved, found, same, defer])
          | none =>
              by_cases possible : 0 < total ({ state with records :=
                (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model)
              · exact Or.inr ⟨⟨key, delivery, observation, true⟩,
                  by simp [step, resolved, found, possible], found⟩
              · exact Or.inr ⟨⟨key, delivery, observation, false⟩,
                  by simp [step, resolved, found, possible, defer], found⟩

theorem registration_persists {model : Model n k} (state : State model) (input : Input)
    (key : Fin k) (record : Record k) (old : lookup state.records key = some record) :
    lookup (step state input).state.records key = some record := by
  rcases step_record_effects state input with same | ⟨added, records, fresh⟩
  · rw [same]
    exact old
  · have different : added.key ≠ key := by
      intro eq
      have also : lookup state.records added.key = some record := by simpa [eq] using old
      rw [fresh] at also
      contradiction
    simp [records, lookup, different, old]

theorem registration_persists_over_inputs {model : Model n k} (inputs : List Input)
    (state : State model) (key : Fin k) (record : Record k)
    (old : lookup state.records key = some record) :
    lookup (inputs.foldl (fun current input => (step current input).state) state).records key =
      some record := by
  induction inputs generalizing state with
  | nil => exact old
  | cons input inputs ih =>
      exact ih (step state input).state (registration_persists state input key record old)

theorem replay_after_inputs {model : Model n k} (state : State model) (inputs : List Input)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k) (record : Record k)
    (resolved : model.resolve observation.source = some key)
    (old : lookup state.records key = some record)
    (same : observation.payload = record.observation.payload)
    (used : record.consumed = true) :
    let later := inputs.foldl (fun current input => (step current input).state) state
    step later (.external delivery observation) = ⟨later, .duplicate⟩ := by
  apply duplicate_unchanged
  · exact resolved
  · exact registration_persists_over_inputs inputs state key record old
  · exact same
  · exact used

theorem step_zero_stays_zero {model : Model n k} (state : State model) (input : Input)
    (h : Fin n) (zero : mass state h = 0) : mass (step state input).state h = 0 := by
  rcases step_record_effects state input with same | ⟨record, records, _⟩
  · simpa only [mass, same] using zero
  · have result := inserted_zero_stays_zero state record h zero
    simpa only [mass, records] using result

theorem step_preserves_shape {model : Model n k} (state : State model) (input : Input) :
    (belief (step state input).state).length = n := belief_shape _

theorem support_equal (rows : List (World n k)) (records : List (Record k)) (i j : Fin n)
    (same : ∀ world ∈ rows, world.weight i = world.weight j) :
    support rows records i = support rows records j := by
  induction rows with
  | nil => rfl
  | cons world rest ih =>
      have head := same world (by simp)
      have tail := ih (fun row member => same row (by simp [member]))
      simp only [support]
      rw [head, tail]

theorem equal_hypotheses_preserved {model : Model n k} (state : State model) (i j : Fin n)
    (prior : model.prior i = model.prior j)
    (same : ∀ world ∈ model.rows, world.weight i = world.weight j) :
    mass state i = mass state j := by
  simp only [mass, prior, support_equal model.rows state.records i j same]

theorem start_positive (model : Model n k) (state : State model)
    (started : start model = some state) : 0 < total state := by
  dsimp only [start] at started
  split at started
  · cases started
    assumption
  · contradiction

theorem step_preserves_positive {model : Model n k} (state : State model) (input : Input)
    (positive : 0 < total state) : 0 < total (step state input).state := by
  cases input with
  | derived parents payload => exact positive
  | external delivery observation =>
      cases resolved : model.resolve observation.source with
      | none => simpa [step, resolved, defer_preserves_total] using positive
      | some key =>
          cases found : lookup state.records key with
          | some previous =>
              by_cases same : observation.payload = previous.observation.payload
              · by_cases used : previous.consumed = true
                · simpa [step, resolved, found, same, used, defer_preserves_total] using positive
                · simpa [step, resolved, found, same, used, defer_preserves_total] using positive
              · simpa [step, resolved, found, same, defer_preserves_total] using positive
          | none =>
              by_cases possible : 0 < total ({ state with records :=
                (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model)
              · rw [applied_transaction state delivery observation key resolved found possible]
                exact possible
              · have zero : total ({ state with records :=
                    (⟨key, delivery, observation, true⟩ : Record k) :: state.records } : State model) = 0 := by omega
                have equal := impossible_preserves_belief state delivery observation key resolved found zero
                simpa only [total, equal] using positive

end Father.Evidence
