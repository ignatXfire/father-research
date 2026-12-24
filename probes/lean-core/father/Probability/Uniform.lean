import Father.Probability.OpenSearch

namespace Father.Probability
open Lambda

theorem natBody_normal (n : Nat) : step (natBody n) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natBody,step,ih]

theorem natData_normal (n : Nat) : step (natData n) = none := by
  simp [natData,step,natBody_normal]

theorem tupleBody_normal (ns : List Nat) : step (tupleBody ns) = none := by
  induction ns with
  | nil => rfl
  | cons n rest ih => simp [tupleBody,step,natData_normal,ih]

theorem tuple_normal (ns : List Nat) : step (tuple ns) = none := by
  simp [tuple,step,tupleBody_normal]

theorem readNatBody_canonical (t : Term) (n : Nat) (parsed : readNatBody t = some n) :
    t = natBody n := by
  induction t generalizing n with
  | var i =>
    cases i with
    | zero => simp [readNatBody] at parsed; subst n; rfl
    | succ i => simp [readNatBody] at parsed
  | lam b => simp [readNatBody] at parsed
  | app f a ihf iha =>
    cases f with
    | var i =>
      cases i with
      | zero => simp [readNatBody] at parsed
      | succ i =>
        cases i with
        | zero =>
          cases h : readNatBody a with
          | none => simp [readNatBody,h] at parsed
          | some k =>
            simp [readNatBody,h] at parsed; subst n
            simp [natBody,iha k h]
        | succ i => simp [readNatBody] at parsed
    | lam b => simp [readNatBody] at parsed
    | app f b => simp [readNatBody] at parsed

theorem readNat_canonical (t : Term) (n : Nat) (parsed : readNat t = some n) : t = natData n := by
  cases t with
  | var i => simp [readNat] at parsed
  | app f a => simp [readNat] at parsed
  | lam body =>
    cases body with
    | var i => simp [readNat] at parsed
    | app f a => simp [readNat] at parsed
    | lam b => exact congrArg (fun term => Term.lam (.lam term)) (readNatBody_canonical b n parsed)

theorem readTupleBody_canonical (t : Term) (ns : List Nat) (parsed : readTupleBody t = some ns) :
    t = tupleBody ns := by
  induction t generalizing ns with
  | var i =>
    cases i with
    | zero => simp [readTupleBody] at parsed
    | succ i =>
      cases i with
      | zero => simp [readTupleBody] at parsed; subst ns; rfl
      | succ i => simp [readTupleBody] at parsed
  | lam b => simp [readTupleBody] at parsed
  | app f a ihf iha =>
    cases f with
    | var i => simp [readTupleBody] at parsed
    | lam b => simp [readTupleBody] at parsed
    | app g head =>
      cases g with
      | var i =>
        cases i with
        | succ i => simp [readTupleBody] at parsed
        | zero =>
          cases hn : readNat head with
          | none => simp [readTupleBody,hn] at parsed
          | some n =>
            cases ht : readTupleBody a with
            | none => simp [readTupleBody,hn,ht] at parsed
            | some tail =>
              simp [readTupleBody,hn,ht] at parsed; subst ns
              simp [tupleBody,readNat_canonical head n hn,iha tail ht]
      | lam b => simp [readTupleBody] at parsed
      | app x y => simp [readTupleBody] at parsed

theorem readTuple_canonical (t : Term) (ns : List Nat) (parsed : readTuple t = some ns) : t = tuple ns := by
  cases t with
  | var i => simp [readTuple] at parsed
  | app f a => simp [readTuple] at parsed
  | lam body =>
    cases body with
    | var i => simp [readTuple] at parsed
    | app f a => simp [readTuple] at parsed
    | lam b => exact congrArg (fun term => Term.lam (.lam term)) (readTupleBody_canonical b ns parsed)

def headStep : Term → Option Term
  | .app (.lam body) argument => some (instantiate body argument)
  | .app f argument => (headStep f).map (fun next => .app next argument)
  | _ => none

theorem headStep_matches (t next : Term) (head : headStep t = some next) : step t = some next := by
  induction t generalizing next with
  | var i => simp [headStep] at head
  | lam b => simp [headStep] at head
  | app f a ihf iha =>
    cases f with
    | var i => simp [headStep] at head
    | lam b => simpa [headStep,step] using head
    | app f b =>
      cases h : headStep (.app f b) with
      | none => simp [headStep,h] at head
      | some sub =>
        have hs := ihf sub h
        simp [headStep,h] at head; subst next
        simp [step,hs]

theorem application_headStep (p next argument : Term) (head : headStep p = some next) :
    step (.app p argument) = some (.app next argument) := by
  have hs := headStep_matches p next head
  cases p with
  | var i => simp [headStep] at head
  | lam b => simp [headStep] at head
  | app f a => simp [step,hs]

/-- A semantics-preserving optimization, not another hypothesis language. Only
canonical constant-data functions, possibly reached by head steps, qualify. -/
def detectUniform : Nat → Term → Option (List Nat)
  | 0,.lam body => readTuple body
  | 0,_ => none
  | fuel+1,.lam body => readTuple body
  | fuel+1,p => (headStep p).bind (detectUniform fuel)

theorem detectUniform_sound (fuel : Nat) (p : Term) (ns : List Nat)
    (detected : detectUniform fuel p = some ns) (argument : Term) :
    ∃ budget, budget ≤ fuel+1 ∧ runFuel budget (.app p argument) = .done (tuple ns) := by
  induction fuel generalizing p with
  | zero =>
    cases p with
    | var i => simp [detectUniform] at detected
    | app f a => simp [detectUniform] at detected
    | lam body =>
      have canonical := readTuple_canonical body ns detected
      subst body
      exact ⟨1,by omega,by simp [runFuel,step,instantiate_closed _ _ (tuple_closed _),tuple_normal]⟩
  | succ fuel ih =>
    cases p with
    | lam body =>
      have canonical := readTuple_canonical body ns detected
      subst body
      exact ⟨1,by omega,by simp [runFuel,step,instantiate_closed _ _ (tuple_closed _),tuple_normal]⟩
    | var i => simp [detectUniform,headStep] at detected
    | app f a =>
      cases h : headStep (.app f a) with
      | none => simp [detectUniform,h] at detected
      | some sub =>
        have found : detectUniform fuel sub = some ns := by simpa [detectUniform,h] using detected
        obtain ⟨budget,bound,done⟩ := ih sub found
        exact ⟨budget+1,by omega,by simpa [runFuel,application_headStep _ _ argument h] using done⟩

end Father.Probability
