import Father.Inference.FiniteReplay

namespace Father.TraceTable
open Language Evidence

abbrev Outcome := List BitSeq
def trace (prediction : Fin n → Fin k → BitSeq) (h : Fin n) : Outcome := List.ofFn (prediction h)
def value (outcome : Outcome) (key : Fin k) : BitSeq := outcome[key.val]?.getD []

theorem value_trace (prediction : Fin n → Fin k → BitSeq) (h : Fin n) (key : Fin k) :
    value (trace prediction h) key = prediction h key := by simp [value,trace]

def distinct : List Outcome → List Outcome
  | [] => []
  | first :: rest => let tail := distinct rest; if first ∈ tail then tail else first :: tail

theorem mem_distinct (outcome : Outcome) (outcomes : List Outcome) :
    outcome ∈ distinct outcomes ↔ outcome ∈ outcomes := by
  induction outcomes generalizing outcome with
  | nil => simp [distinct]
  | cons first rest ih =>
      simp only [distinct]
      split
      · next member =>
          rw [ih]
          constructor
          · intro h; exact List.mem_cons_of_mem first h
          · intro h
            rcases List.mem_cons.mp h with eq | h
            · subst outcome; exact (ih first).mp member
            · exact h
      · simp only [List.mem_cons,ih]

theorem distinct_unique (outcomes : List Outcome) : (distinct outcomes).Nodup := by
  induction outcomes with
  | nil => simp [distinct]
  | cons first rest ih => simp only [distinct]; split <;> simp_all

def world (prediction : Fin n → Fin k → BitSeq) (outcome : Outcome) : World n k where
  values := value outcome
  weight h := if trace prediction h = outcome then 1 else 0

def rows (prediction : Fin n → Fin k → BitSeq) (outcomes : List Outcome) : List (World n k) :=
  outcomes.map (world prediction)

theorem support_rows (prediction : Fin n → Fin k → BitSeq) (outcomes : List Outcome)
    (records : List (Record k)) (h : Fin n) :
    support (rows prediction outcomes) records h =
      (if fits records (world prediction (trace prediction h)) then 1 else 0) *
        outcomes.count (trace prediction h) := by
  induction outcomes with
  | nil => simp [rows,support]
  | cons outcome rest ih =>
      simp only [rows] at ih
      by_cases same : outcome = trace prediction h
      · subst outcome
        simp [rows,support,world,ih,Nat.mul_add,Nat.add_comm]
        rfl
      · simp [rows,support,world,Ne.symm same,ih,same]

def outcomes (prediction : Fin n → Fin k → BitSeq) : List Outcome :=
  distinct ((List.finRange n).map (trace prediction))

theorem trace_count (prediction : Fin n → Fin k → BitSeq) (h : Fin n) :
    (outcomes prediction).count (trace prediction h) = 1 := by
  apply (distinct_unique _).count_of_mem
  apply (mem_distinct _ _).mpr
  exact List.mem_map.mpr ⟨h,List.mem_finRange h,rfl⟩

/-- Row coalescing changes neither the hypothesis indices nor their priors.
Finite trace equality is NOT claimed to be global program equivalence. -/
theorem support_equivalent (prediction : Fin n → Fin k → BitSeq)
    (records : List (Record k)) (h : Fin n) :
    support (rows prediction (outcomes prediction)) records h =
      support (FiniteReplay.rows prediction (List.finRange n)) records h := by
  rw [support_rows,FiniteReplay.support_rows,trace_count,
    (List.nodup_finRange n).count_of_mem (List.mem_finRange h)]
  simp [fits,allows,world,FiniteReplay.row,value_trace]

def model (prediction : Fin n → Fin k → BitSeq) (resolve : SourceId → Option (Fin k))
    (prior : Fin n → Nat) : Model n k where
  rows := rows prediction (outcomes prediction)
  resolve := resolve
  prior := prior
  denominator := 1
  denominator_pos := by decide
  normalized h := by
    rw [support_equivalent]
    exact FiniteReplay.normalized_rows prediction h

theorem mass_equivalent (prediction : Fin n → Fin k → BitSeq)
    (resolve : SourceId → Option (Fin k)) (prior : Fin n → Nat)
    (records : List (Record k)) (pending : List Pending) (h : Fin n) :
    mass (⟨records,pending⟩ : State (model prediction resolve prior)) h =
      mass (⟨records,pending⟩ : State (FiniteReplay.model prediction resolve prior)) h := by
  simp only [mass,model,FiniteReplay.model,support_equivalent]

end Father.TraceTable
