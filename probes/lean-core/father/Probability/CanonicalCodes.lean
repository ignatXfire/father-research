import Father.Probability.ProgramSemantics

namespace Father.Probability
open Lambda

theorem readUnary_reconstruct (bits : BitSeq) (n : Nat) (tail : BitSeq)
    (parsed : readUnary bits = some (n,tail)) : unary n ++ tail = bits := by
  induction bits generalizing n tail with
  | nil => simp [readUnary] at parsed
  | cons b rest ih =>
    cases b with
    | false => simp [readUnary] at parsed; obtain ⟨rfl,rfl⟩ := parsed; rfl
    | true =>
      cases h : readUnary rest with
      | none => simp [readUnary,h] at parsed
      | some pair =>
        obtain ⟨k,remaining⟩ := pair
        simp [readUnary,h] at parsed
        obtain ⟨rfl,rfl⟩ := parsed
        simpa [unary] using congrArg (List.cons true) (ih k remaining h)

theorem parseCode_reconstruct (fuel : Nat) (bits : BitSeq) (term : Term) (tail : BitSeq)
    (parsed : parseCode fuel bits = some (term,tail)) : encode term ++ tail = bits := by
  induction fuel generalizing bits term tail with
  | zero => simp [parseCode] at parsed
  | succ fuel ih =>
    cases bits with
    | nil => simp [parseCode] at parsed
    | cons first rest =>
      cases first with
      | false =>
        cases rest with
        | nil => simp [parseCode] at parsed
        | cons second rest =>
          cases second with
          | false =>
            cases h : readUnary rest with
            | none => simp [parseCode,h] at parsed
            | some pair =>
              obtain ⟨n,remaining⟩ := pair
              simp [parseCode,h] at parsed
              obtain ⟨rfl,rfl⟩ := parsed
              simpa [encode] using congrArg (fun bits => false::false::bits) (readUnary_reconstruct rest n remaining h)
          | true =>
            cases h : parseCode fuel rest with
            | none => simp [parseCode,h] at parsed
            | some pair =>
              obtain ⟨body,remaining⟩ := pair
              simp [parseCode,h] at parsed
              obtain ⟨rfl,rfl⟩ := parsed
              simpa [encode] using congrArg (fun bits => false::true::bits) (ih rest body remaining h)
      | true =>
        cases hf : parseCode fuel rest with
        | none => simp [parseCode,hf] at parsed
        | some pair =>
          obtain ⟨f,remaining⟩ := pair
          cases ha : parseCode fuel remaining with
          | none => simp [parseCode,hf,ha] at parsed
          | some pair =>
            obtain ⟨a,remaining2⟩ := pair
            simp [parseCode,hf,ha] at parsed
            obtain ⟨rfl,rfl⟩ := parsed
            have first := ih rest f remaining hf
            have second := ih remaining a remaining2 ha
            simp [encode,List.append_assoc,second,first]

theorem decode_reconstruct (bits : BitSeq) (term : Term) (parsed : decode bits = some term) : encode term = bits := by
  cases h : parseCode bits.length bits with
  | none => simp [decode,h] at parsed
  | some pair =>
    obtain ⟨actual,tail⟩ := pair
    cases tail with
    | nil =>
      simp [decode,h] at parsed; subst actual
      simpa using parseCode_reconstruct bits.length bits term [] h
    | cons bit tail => simp [decode,h] at parsed

def closedAt (cursor : Nat) : Option Term := do
  let program ← decode (unrank cursor)
  if Scoped 0 program then some program else none

def closedThrough : Nat → List Term
  | 0 => []
  | n+1 => match closedAt n with | none => closedThrough n | some p => p::closedThrough n

theorem closedAt_rank (cursor : Nat) (term : Term) (found : closedAt cursor = some term) :
    rank (encode term) = cursor := by
  cases h : decode (unrank cursor) with
  | none => simp [closedAt,h] at found
  | some actual =>
    by_cases scopedOK : Scoped 0 actual
    · simp [closedAt,h,scopedOK] at found; subst actual
      rw [decode_reconstruct (unrank cursor) term h,rank_unrank]
    · simp [closedAt,h,scopedOK] at found

theorem closedThrough_rank (cursor : Nat) (term : Term) (member : term ∈ closedThrough cursor) :
    rank (encode term) < cursor := by
  induction cursor with
  | zero => simp [closedThrough] at member
  | succ cursor ih =>
    cases h : closedAt cursor with
    | none => have old := ih (by simpa [closedThrough,h] using member); omega
    | some program =>
      have cases_ : term=program ∨ term ∈ closedThrough cursor := by simpa [closedThrough,h] using member
      obtain eq | old := cases_
      · subst program; have := closedAt_rank cursor term h; omega
      · have := ih old; omega

theorem closedThrough_distinct (cursor : Nat) : (closedThrough cursor).Nodup := by
  induction cursor with
  | zero => simp [closedThrough]
  | succ cursor ih =>
    cases h : closedAt cursor with
    | none => simpa [closedThrough,h] using ih
    | some program =>
      have fresh : program ∉ closedThrough cursor := by
        intro member
        have before := closedThrough_rank cursor program member
        have current := closedAt_rank cursor program h
        omega
      simpa [closedThrough,h] using List.nodup_cons.mpr (And.intro fresh ih)

theorem closedThrough_exhaustive (term : Term) (closed : Scoped 0 term) :
    term ∈ closedThrough (rank (encode term)+1) := by
  have decoded : decode (unrank (rank (encode term))) = some term := every_term_enumerated term
  simp [closedThrough,closedAt,decoded,closed]

end Father.Probability
