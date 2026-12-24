import Father.Probability.Refinement

namespace Father.Probability
open Lambda

/-- An unbounded natural cursor enumerates every finite binary word. The order
is an implementation choice, not a prior or an epistemic objective. -/
def unrank : Nat → BitSeq
  | 0 => []
  | n+1 => (n%2 == 1) :: unrank (n/2)
termination_by n => n
decreasing_by omega

def rank : BitSeq → Nat
  | [] => 0
  | false::rest => 2*rank rest+1
  | true::rest => 2*rank rest+2

theorem unrank_rank (bits : BitSeq) : unrank (rank bits) = bits := by
  induction bits with
  | nil => simp [rank,unrank]
  | cons bit rest ih =>
    cases bit with
    | false =>
      simp only [rank,unrank]
      have div : (2*rank rest)/2 = rank rest := by omega
      have rem : (2*rank rest)%2 = 0 := by omega
      simp [div,rem,ih]
    | true =>
      have shape : 2*rank rest+2 = (2*rank rest+1)+1 := by omega
      simp only [rank,shape,unrank]
      have div : (2*rank rest+1)/2 = rank rest := by omega
      have rem : (2*rank rest+1)%2 = 1 := by omega
      simp [div,rem,ih]

theorem rank_unrank (n : Nat) : rank (unrank n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [rank,unrank]
    | succ n =>
      have h := ih (n/2) (by omega)
      simp only [unrank]
      by_cases odd : n%2=1
      · simp only [odd,beq_self_eq_true,rank,h]; omega
      · have rem : n%2=0 := by omega
        simp only [rem,show (0==1)=false from rfl,rank,h]; omega

theorem every_term_enumerated (term : Term) :
    decode (unrank (rank (encode term))) = some term := by
  rw [unrank_rank,decode_encode]

theorem every_closed_term_enumerated (term : Term) (closed : Scoped 0 term) :
    ∃ cursor, decode (unrank cursor) = some term ∧ Scoped 0 term :=
  ⟨rank (encode term),every_term_enumerated term,closed⟩

/-- The ideal finite-round service count has no fixed maximum candidate ID.
The actual host implements epochs and preserves each epoch cursor. -/
def serviceCount (round birth : Nat) : Nat := round+1-birth

theorem service_monotone (round birth : Nat) :
    serviceCount round birth ≤ serviceCount (round+1) birth := by
  simp only [serviceCount]; omega

theorem service_unbounded (birth quota : Nat) :
    quota ≤ serviceCount (birth+quota) birth := by
  simp only [serviceCount]; omega

def escape : BitSeq → BitSeq
  | [] => [false]
  | bit::rest => true::bit::escape rest

def readEscape : BitSeq → Option (BitSeq × BitSeq)
  | false::rest => some ([],rest)
  | true::bit::rest => (readEscape rest).map (fun (bits,tail) => (bit::bits,tail))
  | _ => none

theorem escape_roundtrip (bits tail : BitSeq) :
    readEscape (escape bits ++ tail) = some (bits,tail) := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [escape,readEscape,ih]

/-- A fixed version/type tag, then self-delimited key and payload. Appending an
observation cannot recode any old prefix. Source metadata belongs in payload. -/
def frame (key : Nat) (payload : BitSeq) : BitSeq :=
  [true,false] ++ escape (unrank key) ++ escape payload

def readFrame (bits : BitSeq) : Option (Nat × BitSeq × BitSeq) := do
  match bits with
  | true::false::rest =>
    let (identity,tail) ← readEscape rest
    let (payload,tail) ← readEscape tail
    pure (rank identity,payload,tail)
  | _ => none

theorem frame_roundtrip (key : Nat) (payload tail : BitSeq) :
    readFrame (frame key payload ++ tail) = some (key,payload,tail) := by
  simp [frame,readFrame,List.append_assoc,escape_roundtrip,rank_unrank]

inductive RecordInput where
  | external (key : Nat) (payload : BitSeq)
  | derived (parents : List Nat) (payload : BitSeq)
  deriving Repr, BEq

structure Projection where
  registry : List (Nat × BitSeq) := []
  bits : BitSeq := []
  pending : List RecordInput := []
  deriving Repr, BEq

def findRecord : List (Nat × BitSeq) → Nat → Option BitSeq
  | [],_ => none
  | (key,payload)::rest,wanted => if key=wanted then some payload else findRecord rest wanted

def project (state : Projection) (input : RecordInput) : Projection :=
  match input with
  | .derived _ _ => {state with pending := state.pending ++ [input]}
  | .external key payload =>
    match findRecord state.registry key with
    | some old => if old=payload then state else {state with pending := state.pending ++ [input]}
    | none => {state with registry := (key,payload)::state.registry,bits := state.bits ++ frame key payload}

theorem derived_not_external (state : Projection) (parents : List Nat) (payload : BitSeq) :
    (project state (.derived parents payload)).bits = state.bits := rfl

theorem repeated_external_not_reapplied (state : Projection) (key : Nat) (payload : BitSeq)
    (old : findRecord state.registry key = some payload) :
    project state (.external key payload) = state := by simp [project,old]

theorem conflict_does_not_rewrite (state : Projection) (key : Nat) (old payload : BitSeq)
    (registered : findRecord state.registry key = some old) (different : old ≠ payload) :
    (project state (.external key payload)).bits = state.bits := by simp [project,registered,different]

theorem projection_append_only (state : Projection) (input : RecordInput) :
    ∃ tail, (project state input).bits = state.bits ++ tail := by
  cases input with
  | derived => exact ⟨[],by simp [project]⟩
  | external key payload =>
    cases h : findRecord state.registry key with
    | none => exact ⟨frame key payload,by simp [project,h]⟩
    | some old =>
      by_cases same : old=payload <;> exact ⟨[],by simp [project,h,same]⟩

theorem newly_applied_then_duplicate (state : Projection) (key : Nat) (payload : BitSeq)
    (fresh : findRecord state.registry key = none) :
    let next := project state (.external key payload)
    project next (.external key payload) = next := by
  simp [project,fresh,findRecord]

end Father.Probability
