import Father.Probability.Semimeasure

namespace Father.Probability
open Lambda

/-- Exact 2^(-length), by repeated rational halving. -/
def codeWeight : BitSeq → Rat
  | [] => 1
  | _::rest => codeWeight rest / 2

theorem codeWeight_positive (code : BitSeq) : 0 < codeWeight code := by
  induction code with
  | nil => decide
  | cons bit rest ih => simp only [codeWeight]; grind

theorem codeWeight_scaled (code : BitSeq) : codeWeight code * (2 : Rat)^code.length = 1 := by
  induction code with
  | nil => simp [codeWeight]
  | cons bit rest ih => simp only [codeWeight,List.length_cons,Rat.pow_succ]; grind

inductive CodeTree where
  | vacant | occupied | branch (left right : CodeTree)
  deriving Repr, BEq, DecidableEq

def freeMass : CodeTree → Rat
  | .vacant => 1
  | .occupied => 0
  | .branch l r => (freeMass l + freeMass r)/2

theorem freeMass_bounds (tree : CodeTree) : 0 ≤ freeMass tree ∧ freeMass tree ≤ 1 := by
  induction tree with
  | vacant => decide
  | occupied => decide
  | branch l r il ir => simp only [freeMass]; grind

def Occupied : CodeTree → BitSeq → Prop
  | .occupied,[] => True
  | .branch l _,false::rest => Occupied l rest
  | .branch _ r,true::rest => Occupied r rest
  | _,_ => False

def reserve : BitSeq → CodeTree → Option CodeTree
  | [],tree => if freeMass tree = 1 then some .occupied else none
  | false::rest,.vacant => (reserve rest .vacant).map (fun l => .branch l .vacant)
  | true::rest,.vacant => (reserve rest .vacant).map (fun r => .branch .vacant r)
  | false::rest,.branch l r => (reserve rest l).map (fun next => .branch next r)
  | true::rest,.branch l r => (reserve rest r).map (fun next => .branch l next)
  | _::_,.occupied => none

theorem reserve_mass (code : BitSeq) (old next : CodeTree)
    (reserved : reserve code old = some next) :
    freeMass next + codeWeight code = freeMass old := by
  induction code generalizing old next with
  | nil =>
    simp only [reserve] at reserved
    split at reserved
    · cases reserved; simp only [freeMass,codeWeight]; grind
    · contradiction
  | cons bit rest ih =>
    cases old with
    | occupied => simp [reserve] at reserved
    | vacant =>
      cases h : reserve rest .vacant with
      | none => cases bit <;> simp [reserve,h] at reserved
      | some sub =>
        have hm := ih .vacant sub h
        cases bit <;> simp [reserve,h] at reserved <;> subst next <;>
          simp only [freeMass,codeWeight] at hm ⊢ <;> grind
    | branch l r =>
      cases bit with
      | false =>
        cases h : reserve rest l with
        | none => simp [reserve,h] at reserved
        | some sub =>
          have hm := ih l sub h
          simp [reserve,h] at reserved; subst next
          simp only [freeMass,codeWeight]; grind
      | true =>
        cases h : reserve rest r with
        | none => simp [reserve,h] at reserved
        | some sub =>
          have hm := ih r sub h
          simp [reserve,h] at reserved; subst next
          simp only [freeMass,codeWeight]; grind

theorem no_occupied_free (tree : CodeTree) (empty : ∀ code, ¬ Occupied tree code) :
    freeMass tree = 1 := by
  induction tree with
  | vacant => rfl
  | occupied => exact False.elim (empty [] trivial)
  | branch l r il ir =>
    have hl := il (fun code h => empty (false::code) h)
    have hr := ir (fun code h => empty (true::code) h)
    simp only [freeMass,hl,hr]; grind

def Separated (code : BitSeq) (tree : CodeTree) : Prop :=
  ∀ old, Occupied tree old → ¬ ∃ suffix, code ++ suffix = old ∨ old ++ suffix = code

theorem separated_reservable (code : BitSeq) (tree : CodeTree) (apart : Separated code tree) :
    ∃ next, reserve code tree = some next := by
  induction code generalizing tree with
  | nil =>
    have empty : ∀ old, ¬ Occupied tree old := by
      intro old h
      exact apart old h ⟨old,Or.inl (by simp)⟩
    exact ⟨.occupied,by simp [reserve,no_occupied_free tree empty]⟩
  | cons bit rest ih =>
    cases tree with
    | occupied =>
      exact False.elim (apart [] trivial ⟨bit::rest,Or.inr (by simp)⟩)
    | vacant =>
      obtain ⟨sub,h⟩ := ih .vacant (by intro old h; cases old <;> contradiction)
      cases bit
      · exact ⟨.branch sub .vacant,by simp [reserve,h]⟩
      · exact ⟨.branch .vacant sub,by simp [reserve,h]⟩
    | branch l r =>
      cases bit with
      | false =>
        have inner : Separated rest l := by
          intro old ho ⟨suffix,conflict⟩
          apply apart (false::old) ho
          exact ⟨suffix,by simpa using conflict⟩
        obtain ⟨sub,h⟩ := ih l inner
        exact ⟨.branch sub r,by simp [reserve,h]⟩
      | true =>
        have inner : Separated rest r := by
          intro old ho ⟨suffix,conflict⟩
          apply apart (true::old) ho
          exact ⟨suffix,by simpa using conflict⟩
        obtain ⟨sub,h⟩ := ih r inner
        exact ⟨.branch l sub,by simp [reserve,h]⟩

theorem reserve_origin (code word : BitSeq) (old next : CodeTree)
    (reserved : reserve code old = some next) (present : Occupied next word) :
    Occupied old word ∨ word = code := by
  induction code generalizing old next word with
  | nil =>
    simp only [reserve] at reserved
    split at reserved
    · cases reserved
      cases word with
      | nil => exact Or.inr rfl
      | cons => contradiction
    · contradiction
  | cons bit rest ih =>
    cases old with
    | occupied => simp [reserve] at reserved
    | vacant =>
      cases h : reserve rest .vacant with
      | none => cases bit <;> simp [reserve,h] at reserved
      | some sub =>
        cases bit <;> simp [reserve,h] at reserved <;> subst next
        all_goals
          cases word with
          | nil => contradiction
          | cons b tail =>
            cases b <;> simp only [Occupied] at present
            all_goals
              first
              | contradiction
              | obtain h' | eq := ih tail .vacant sub h present
                · cases tail <;> contradiction
                · subst tail; exact Or.inr rfl
    | branch l r =>
      cases bit with
      | false =>
        cases h : reserve rest l with
        | none => simp [reserve,h] at reserved
        | some sub =>
          simp [reserve,h] at reserved; subst next
          cases word with
          | nil => contradiction
          | cons b tail =>
            cases b with
            | true => exact Or.inl present
            | false =>
              obtain h' | eq := ih tail l sub h present
              · exact Or.inl h'
              · subst tail; exact Or.inr rfl
      | true =>
        cases h : reserve rest r with
        | none => simp [reserve,h] at reserved
        | some sub =>
          simp [reserve,h] at reserved; subst next
          cases word with
          | nil => contradiction
          | cons b tail =>
            cases b with
            | false => exact Or.inl present
            | true =>
              obtain h' | eq := ih tail r sub h present
              · exact Or.inl h'
              · subst tail; exact Or.inr rfl

def prior (term : Term) : Rat := codeWeight (encode term)
def priorSum : List Term → Rat
  | [] => 0
  | t::rest => prior t + priorSum rest

structure Packing (programs : List Term) where
  tree : CodeTree
  exact_mass : freeMass tree + priorSum programs = 1
  origin : ∀ word, Occupied tree word → ∃ t ∈ programs, encode t = word

theorem fresh_program_separated (t : Term) (programs : List Term) (packing : Packing programs)
    (fresh : t ∉ programs) : Separated (encode t) packing.tree := by
  intro old occupied ⟨suffix,conflict⟩
  obtain ⟨other,member,encoded⟩ := packing.origin old occupied
  have different : other ≠ t := by intro eq; subst other; exact fresh member
  rcases conflict with left | right
  · have endcode : suffix = [] := encode_prefix_free t other suffix (by simpa [encoded] using left)
    have eq : encode t = encode other := by simpa [endcode,encoded] using left
    exact different (encode_injective t other eq).symm
  · have endcode : suffix = [] := encode_prefix_free other t suffix (by simpa [encoded] using right)
    have eq : encode other = encode t := by simpa [endcode,encoded] using right
    exact different (encode_injective other t eq)

theorem finite_packing (programs : List Term) (distinct : programs.Nodup) : Nonempty (Packing programs) := by
  induction programs with
  | nil =>
    exact ⟨⟨.vacant,by change (1 : Rat)+0=1; grind,by intro word h; cases word <;> contradiction⟩⟩
  | cons t rest ih =>
    have fresh : t ∉ rest := (List.nodup_cons.mp distinct).1
    obtain ⟨old⟩ := ih (List.nodup_cons.mp distinct).2
    obtain ⟨next,reserved⟩ := separated_reservable (encode t) old.tree
      (fresh_program_separated t rest old fresh)
    have mass := reserve_mass (encode t) old.tree next reserved
    refine ⟨⟨next,?_,?_⟩⟩
    · have previous := old.exact_mass
      simp only [priorSum,prior]
      grind
    · intro word occupied
      obtain before | eq := reserve_origin (encode t) word old.tree next reserved occupied
      · obtain ⟨other,member,encoded⟩ := old.origin word before
        exact ⟨other,by simp [member],encoded⟩
      · exact ⟨t,by simp,eq.symm⟩

/-- Kraft for every finite set of the actual Term codes, hence also for every
finite set of admissible closed program codes. No finite-pool normalization. -/
theorem finite_kraft (programs : List Term) (distinct : programs.Nodup) : priorSum programs ≤ 1 := by
  obtain ⟨packing⟩ := finite_packing programs distinct
  have mass := packing.exact_mass
  have bounds := freeMass_bounds packing.tree
  grind

end Father.Probability
