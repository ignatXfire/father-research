import Father.Core.EvidenceUpdate
import Father.Language.Expr

namespace Father.FiniteReplay
open Evidence Language

/-- One possible complete deterministic trace per candidate, not all bit worlds. -/
def row (prediction : Fin n → Fin k → BitSeq) (candidate : Fin n) : World n k where
  values := prediction candidate
  weight h := if candidate = h then 1 else 0

def rows (prediction : Fin n → Fin k → BitSeq) (ids : List (Fin n)) : List (World n k) :=
  ids.map (row prediction)

theorem support_rows (prediction : Fin n → Fin k → BitSeq) (ids : List (Fin n))
    (records : List (Record k)) (h : Fin n) :
    support (rows prediction ids) records h =
      (if fits records (row prediction h) then 1 else 0) * ids.count h := by
  induction ids with
  | nil => simp [rows, support]
  | cons a rest ih =>
      simp only [rows] at ih
      by_cases same : a = h
      · subst a
        simp [rows, support, row, ih, Nat.mul_add, Nat.add_comm]
        rfl
      · simp [rows, support, row, same, ih]

theorem normalized_rows (prediction : Fin n → Fin k → BitSeq) (h : Fin n) :
    support (rows prediction (List.finRange n)) [] h = 1 := by
  rw [support_rows]
  rw [(List.nodup_finRange n).count_of_mem (List.mem_finRange h)]
  simp [fits]

def model (prediction : Fin n → Fin k → BitSeq) (resolve : SourceId → Option (Fin k))
    (prior : Fin n → Nat) : Model n k where
  rows := rows prediction (List.finRange n)
  resolve := resolve
  prior := prior
  denominator := 1
  denominator_pos := by decide
  normalized := normalized_rows prediction

/-- Exact finite deterministic likelihood. A candidate has ONE complete trace. -/
theorem deterministic_mass (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (model prediction resolve prior)) (h : Fin n) :
    mass state h = prior h * (if fits state.records (row prediction h) then 1 else 0) := by
  simp only [mass, model, support_rows]
  rw [(List.nodup_finRange n).count_of_mem (List.mem_finRange h)]
  simp

theorem indistinguishable_preserved (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (state : State (model prediction resolve prior)) (i j : Fin n)
    (samePrediction : prediction i = prediction j) (samePrior : prior i = prior j) :
    mass state i = mass state j := by
  rw [deterministic_mass, deterministic_mass, samePrior]
  simp [fits, allows, row, samePrediction]

def direct (m : Model n k) (records : List (Record k)) : State m := ⟨records, []⟩

/-- Tail-first representation: records are stored newest first, deliveries oldest first. -/
def replayRecords (m : Model n k) : List (Record k) → State m
  | [] => ⟨[], []⟩
  | record :: rest =>
      (step (replayRecords m rest) (.external record.delivery record.observation)).state

private theorem map_sum_mono (indices : List α) (f g : α → Nat)
    (le : ∀ a ∈ indices, f a ≤ g a) : (indices.map f).sum ≤ (indices.map g).sum := by
  induction indices with
  | nil => simp
  | cons a rest ih =>
      have head := le a (by simp)
      have tail := ih (fun b hb => le b (by simp [hb]))
      simp only [List.map_cons, List.sum_cons]
      omega

theorem total_restrict (m : Model n k) (records : List (Record k)) (record : Record k) :
    total (direct m (record :: records)) ≤ total (direct m records) := by
  change (List.ofFn (fun h => m.prior h * support m.rows (record :: records) h)).sum ≤
    (List.ofFn (fun h => m.prior h * support m.rows records h)).sum
  have result := map_sum_mono (List.finRange n)
    (fun h => m.prior h * support m.rows (record :: records) h)
    (fun h => m.prior h * support m.rows records h)
    (fun h _ => Nat.mul_le_mul_left _ (support_restrict _ _ _ _))
  simpa [List.finRange, List.map_ofFn, Function.comp_def] using result

theorem lookup_none (records : List (Record k)) (key : Fin k)
    (fresh : key ∉ records.map Record.key) : lookup records key = none := by
  induction records with
  | nil => rfl
  | cons record rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at fresh
      simp [lookup, Ne.symm fresh.1, ih fresh.2]

/-- New context, new prior: no old posterior is an argument. Feasibility is explicit;
when it fails the existing step retains pending instead (see impossible_transaction).
Unique canonical records, resolved mapping, consumed flags and joint feasibility are
checkable adapter/model obligations, NOT assumptions about physical sensor truth. -/
theorem replay_equals_direct (m : Model n k) (records : List (Record k))
    (unique : (records.map Record.key).Nodup)
    (resolved : ∀ r ∈ records, m.resolve r.observation.source = some r.key)
    (consumed : ∀ r ∈ records, r.consumed = true)
    (feasible : 0 < total (direct m records)) :
    replayRecords m records = direct m records := by
  induction records with
  | nil => rfl
  | cons record rest ih =>
      have nd := List.nodup_cons.mp unique
      have tailPositive : 0 < total (direct m rest) := by
        have le := total_restrict m rest record
        omega
      have tail := ih nd.2 (fun r hr => resolved r (by simp [hr]))
        (fun r hr => consumed r (by simp [hr])) tailPositive
      have fresh := lookup_none rest record.key nd.1
      have used := consumed record (by simp)
      have res := resolved record (by simp)
      cases record with
      | mk key delivery observation flag =>
          simp only at used
          subst flag
          simp only [replayRecords, tail]
          rw [applied_transaction (direct m rest) delivery observation key res fresh feasible]
          rfl

theorem replay_mass_from_new_prior (m : Model n k) (records : List (Record k))
    (unique : (records.map Record.key).Nodup)
    (resolved : ∀ r ∈ records, m.resolve r.observation.source = some r.key)
    (consumed : ∀ r ∈ records, r.consumed = true)
    (feasible : 0 < total (direct m records)) (h : Fin n) :
    mass (replayRecords m records) h = m.prior h * support m.rows records h := by
  rw [replay_equals_direct m records unique resolved consumed feasible]
  rfl

def runInputs {m : Model n k} (state : State m) (inputs : List Input) : State m :=
  inputs.foldl (fun state input => (step state input).state) state

theorem derived_chain_no_amplification {m : Model n k} (state : State m)
    (parents : Provenance) (payload : BitSeq) (count : Nat) :
    belief (runInputs state (List.replicate count (.derived parents payload))) = belief state := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
      simp only [List.replicate_succ, runInputs, List.foldl_cons]
      rw [← runInputs, ih]
      rfl

theorem duplicate_after_replay {m : Model n k} (state : State m) (inputs : List Input)
    (delivery : Nat) (observation : ExternalObservation) (key : Fin k) (record : Record k)
    (resolved : m.resolve observation.source = some key)
    (old : lookup state.records key = some record)
    (same : observation.payload = record.observation.payload) (used : record.consumed = true) :
    step (runInputs state inputs) (.external delivery observation) =
      ⟨runInputs state inputs, .duplicate⟩ :=
  replay_after_inputs state inputs delivery observation key record resolved old same used

end Father.FiniteReplay
