import Father.Experience.Deterministic

namespace Father.Experience
open Evidence

inductive Origin where
  | external | intervention | derived
  deriving Repr, BEq, DecidableEq

/-- Event identity is scoped by context. The camera/source and delivery identities
are separate. The hash is diagnostic; correctness uses the entire payload. -/
structure Event where
  eventId : Nat
  sourceId : Nat
  contextId : Nat
  deliveryId : Nat
  payloadHash : String
  payload : BitSeq
  origin : Origin
  dependencies : List Nat
  deriving Repr, BEq, DecidableEq

structure Adapter where
  contextId : Nat
  knownSources : List Nat
  deriving Repr, BEq, DecidableEq

inductive Reason where
  | wrongContext | unknownSource | derivedInformation | unknownDependency
  | dependentInformation | payloadConflict
  | core (reason : PendingReason)
  deriving Repr, BEq, DecidableEq

inductive OperationReason where
  | invalidSupportExpansion | nonpositivePrior
  deriving Repr, BEq, DecidableEq

structure Receipt where
  event : Event
  reason : Reason
  deriving Repr, BEq, DecidableEq

structure ContextState (model : Model n k) where
  adapter : Adapter
  rawJournal : List Event := []
  bindings : List Event := []
  evidence : State model := ⟨[], []⟩
  pending : List Receipt := []
  operations : List OperationReason := []
  deriving Repr, BEq

inductive IngestStatus where
  | applied | duplicate | pending (reason : Reason)
  deriving Repr, BEq, DecidableEq

structure ContextOutcome (model : Model n k) where
  state : ContextState model
  status : IngestStatus
  deriving Repr, BEq

def empty (model : Model n k) (adapter : Adapter) : ContextState model := { adapter := adapter }

def findEvent : List Event → Nat → Option Event
  | [], _ => none
  | event :: rest, key => if event.eventId = key then some event else findEvent rest key

/-- Transport delivery and diagnostic fingerprint may vary. Full authoritative
content cannot change for a bound event. Hash collision freedom is not assumed. -/
def sameContent (first second : Event) : Prop :=
  first.eventId = second.eventId ∧ first.sourceId = second.sourceId ∧
  first.contextId = second.contextId ∧ first.payload = second.payload ∧
  first.origin = second.origin ∧ first.dependencies = second.dependencies

instance (a b : Event) : Decidable (sameContent a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def coreInput (event : Event) : Input :=
  .external event.deliveryId ⟨event.eventId, event.payload⟩

/-- This conservative adapter never multiplies a dependent delivery as a fresh
independent fact. A future joint-dependency adapter requires a separate model. -/
def classify (adapter : Adapter) (bindings : List Event) (event : Event) : Except Reason Input :=
  if event.origin = .derived then .error .derivedInformation
  else if event.contextId ≠ adapter.contextId then .error .wrongContext
  else if event.sourceId ∉ adapter.knownSources then .error .unknownSource
  else if event.dependencies.any (fun parent => (findEvent bindings parent).isNone) then
    .error .unknownDependency
  else if event.dependencies ≠ [] then .error .dependentInformation
  else match findEvent bindings event.eventId with
    | some old => if sameContent event old then .ok (coreInput event) else .error .payloadConflict
    | none => .ok (coreInput event)

def register (adapter : Adapter) (bindings : List Event) (event : Event) : List Event :=
  if event.contextId = adapter.contextId ∧ event.sourceId ∈ adapter.knownSources then
    match findEvent bindings event.eventId with
    | some _ => bindings
    | none => event :: bindings
  else bindings

def status (outcome : Evidence.Status) : IngestStatus := match outcome with
  | .applied => .applied
  | .duplicate => .duplicate
  | .pending why => .pending (.core why)

/-- An alternative executor is accepted only together with a proof that its whole
transition equals Evidence.step. The proof is erased, not replaced by a flag. -/
def ingestUsing (advance : State model → Input → Outcome model)
    (_correct : ∀ state input, advance state input = step state input)
    (state : ContextState model) (event : Event) : ContextOutcome model :=
  let recorded := { state with rawJournal := event :: state.rawJournal }
  match classify state.adapter state.bindings event with
  | .error why =>
      ⟨{ recorded with pending := ⟨event, why⟩ :: state.pending }, .pending why⟩
  | .ok input =>
      let result := advance state.evidence input
      let next := { recorded with evidence := result.state, bindings := register state.adapter state.bindings event }
      match result.status with
      | .pending why =>
          ⟨{ next with pending := ⟨event, .core why⟩ :: state.pending }, .pending (.core why)⟩
      | other => ⟨next, status other⟩

def ingest (state : ContextState model) (event : Event) : ContextOutcome model :=
  ingestUsing step (fun _ _ => rfl) state event

theorem ingestUsing_eq (advance : State model → Input → Outcome model)
    (correct : ∀ state input, advance state input = step state input)
    (state : ContextState model) (event : Event) :
    ingestUsing advance correct state event = ingest state event := by
  simp only [ingestUsing, ingest, correct]

theorem ingest_journal (state : ContextState model) (event : Event) :
    (ingest state event).state.rawJournal = event :: state.rawJournal := by
  unfold ingest ingestUsing
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem ingest_adapter (state : ContextState model) (event : Event) :
    (ingest state event).state.adapter = state.adapter := by
  unfold ingest ingestUsing
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem rejected_preserves_evidence (state : ContextState model) (event : Event) (why : Reason)
    (rejected : classify state.adapter state.bindings event = .error why) :
    (ingest state event).state.evidence = state.evidence := by
  simp [ingest, ingestUsing, rejected]

theorem derived_no_evidence (state : ContextState model) (event : Event)
    (derived : event.origin = .derived) :
    (ingest state event).state.evidence = state.evidence := by
  apply rejected_preserves_evidence state event .derivedInformation
  simp [classify, derived]

theorem delegated_evidence (state : ContextState model) (event : Event) (input : Input)
    (accepted : classify state.adapter state.bindings event = .ok input) :
    (ingest state event).state.evidence = (step state.evidence input).state := by
  simp only [ingest, ingestUsing, accepted]
  split <;> rfl

theorem ingest_preserves_positive (state : ContextState model) (event : Event)
    (positive : 0 < total state.evidence) :
    0 < total (ingest state event).state.evidence := by
  cases accepted : classify state.adapter state.bindings event with
  | error why => rw [rejected_preserves_evidence _ _ _ accepted]; exact positive
  | ok input => rw [delegated_evidence _ _ _ accepted]; exact step_preserves_positive _ _ positive

theorem canonical_duplicate_no_evidence {model : Model n k} (state : ContextState model) (event : Event)
    (accepted : classify state.adapter state.bindings event = .ok (coreInput event))
    (key : Fin k) (record : Record k)
    (resolved : model.resolve event.eventId = some key)
    (found : lookup state.evidence.records key = some record)
    (same : event.payload = record.observation.payload)
    (used : record.consumed = true) :
    (ingest state event).state.evidence = state.evidence := by
  rw [delegated_evidence _ _ _ accepted]
  rw [show coreInput event = .external event.deliveryId ⟨event.eventId, event.payload⟩ from rfl]
  rw [duplicate_unchanged _ _ _ _ _ resolved found same used]

def process (state : ContextState model) (events : List Event) : ContextState model :=
  events.foldl (fun current event => (ingest current event).state) state

def replay (model : Model n k) (adapter : Adapter) (events : List Event) : ContextState model :=
  process (empty model adapter) events

def processUsing (advance : State model → Input → Outcome model)
    (correct : ∀ state input, advance state input = step state input)
    (state : ContextState model) (events : List Event) : ContextState model :=
  events.foldl (fun current event => (ingestUsing advance correct current event).state) state

theorem processUsing_eq (advance : State model → Input → Outcome model)
    (correct : ∀ state input, advance state input = step state input)
    (state : ContextState model) (events : List Event) :
    processUsing advance correct state events = process state events := by
  simp only [processUsing, ingestUsing_eq, process]

def replayUsing (model : Model n k) (advance : State model → Input → Outcome model)
    (correct : ∀ state input, advance state input = step state input)
    (adapter : Adapter) (events : List Event) : ContextState model :=
  processUsing advance correct (empty model adapter) events

theorem replayUsing_eq (model : Model n k) (advance : State model → Input → Outcome model)
    (correct : ∀ state input, advance state input = step state input)
    (adapter : Adapter) (events : List Event) :
    replayUsing model advance correct adapter events = replay model adapter events := by
  exact processUsing_eq _ _ _ _

theorem process_journal (state : ContextState model) (events : List Event) :
    (process state events).rawJournal = events.reverse ++ state.rawJournal := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
      change (process (ingest state event).state events).rawJournal = _
      rw [ih, ingest_journal]
      simp [List.reverse_cons, List.append_assoc]

theorem replay_journal (model : Model n k) (adapter : Adapter) (events : List Event) :
    (replay model adapter events).rawJournal = events.reverse := by
  simp [replay, process_journal, empty]

theorem process_adapter (state : ContextState model) (events : List Event) :
    (process state events).adapter = state.adapter := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
      change (process (ingest state event).state events).adapter = _
      rw [ih, ingest_adapter]

theorem replay_adapter (model : Model n k) (adapter : Adapter) (events : List Event) :
    (replay model adapter events).adapter = adapter := by
  simp only [replay, process_adapter, empty]

theorem replay_incremental (model : Model n k) (adapter : Adapter)
    (events : List Event) (event : Event) :
    replay model adapter (events ++ [event]) = (ingest (replay model adapter events) event).state := by
  simp [replay, process, List.foldl_append]

/-- Canonical replay takes a declared model and complete raw deliveries, never an
old posterior. Previously pending observations can become feasible in the new model. -/
def rebuild (newModel : Model newN k) (old : ContextState oldModel) : ContextState newModel :=
  { replay newModel old.adapter old.rawJournal.reverse with operations := old.operations }

def rebuildUsing (newModel : Model newN k) (advance : State newModel → Input → Outcome newModel)
    (correct : ∀ state input, advance state input = step state input)
    (old : ContextState oldModel) : ContextState newModel :=
  { replayUsing newModel advance correct old.adapter old.rawJournal.reverse with operations := old.operations }

theorem rebuildUsing_eq (newModel : Model newN k) (advance : State newModel → Input → Outcome newModel)
    (correct : ∀ state input, advance state input = step state input)
    (old : ContextState oldModel) : rebuildUsing newModel advance correct old = rebuild newModel old := by
  simp only [rebuildUsing, rebuild, replayUsing_eq]

theorem rebuild_conserves_journal (newModel : Model newN k) (old : ContextState oldModel) :
    (rebuild newModel old).rawJournal = old.rawJournal := by
  simp [rebuild, replay_journal]

theorem rebuildUsing_conserves_journal (newModel : Model newN k)
    (advance : State newModel → Input → Outcome newModel)
    (correct : ∀ state input, advance state input = step state input)
    (old : ContextState oldModel) :
    (rebuildUsing newModel advance correct old).rawJournal = old.rawJournal := by
  rw [rebuildUsing_eq]
  exact rebuild_conserves_journal _ _

theorem rebuild_preserves_operations (newModel : Model newN k) (old : ContextState oldModel) :
    (rebuild newModel old).operations = old.operations := rfl

theorem rebuild_evidence_fresh_replay (newModel : Model newN k) (old : ContextState oldModel) :
    (rebuild newModel old).evidence = (replay newModel old.adapter old.rawJournal.reverse).evidence := rfl

def externalArchive (state : ContextState model) : List Event :=
  state.rawJournal.filter (fun event => event.origin != .derived)

theorem rebuild_conserves_external (newModel : Model newN k) (old : ContextState oldModel) :
    externalArchive (rebuild newModel old) = externalArchive old := by
  simp only [externalArchive, rebuild_conserves_journal]

structure Snapshot where
  adapter : Adapter
  events : List Event
  operations : List OperationReason
  deriving Repr, BEq, DecidableEq

def snapshot (state : ContextState model) : Snapshot := ⟨state.adapter, state.rawJournal.reverse, state.operations⟩
def restore (model : Model n k) (saved : Snapshot) : ContextState model :=
  { replay model saved.adapter saved.events with operations := saved.operations }

theorem restore_snapshot_replay (model : Model n k) (adapter : Adapter) (events : List Event) :
    restore model (snapshot (replay model adapter events)) = replay model adapter events := by
  unfold restore snapshot
  rw [replay_adapter, replay_journal, List.reverse_reverse]

theorem snapshot_preserves_operations (model : Model n k) (state : ContextState model) :
    (restore model (snapshot state)).operations = state.operations := rfl

/-- Exact rational distribution in common-denominator representation. The sum of
numerators equals its strictly positive denominator, hence the represented sum is 1. -/
structure Distribution where
  weights : List Nat
  denominator : Nat
  positive : 0 < denominator
  normalized : weights.sum = denominator
  deriving Repr

def normalize (state : State model) : Option Distribution :=
  if positive : 0 < total state then some ⟨belief state, total state, positive, rfl⟩ else none

theorem normalize_weights (state : State model) (distribution : Distribution)
    (given : normalize state = some distribution) : distribution.weights = belief state := by
  unfold normalize at given
  split at given
  · cases given; rfl
  · contradiction

theorem normalize_zero (state : State model) (zero : total state = 0) : normalize state = none := by
  simp [normalize, zero]

/-- Independent per-context beliefs; this is not a hidden hierarchical world model. -/
structure ExperienceState (models : Fin contexts → Model n k) where
  states : (context : Fin contexts) → ContextState (models context)
  journal : List Event := []

def route {models : Fin contexts → Model n k} (state : ExperienceState models) (context : Fin contexts) (event : Event) :
    ExperienceState models :=
  ⟨fun other => if same : other = context then same.symm ▸ (ingest (state.states context) event).state
    else state.states other, event :: state.journal⟩

theorem context_isolation {models : Fin contexts → Model n k} (state : ExperienceState models) (context other : Fin contexts)
    (event : Event) (different : other ≠ context) :
    (route state context event).states other = state.states other := by
  simp [route, different]

end Father.Experience
