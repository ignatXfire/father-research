import Father.Probability.ProgramSemantics

/- Virtual syntax is an execution representation of the EXISTING lambda terms,
not a hypothesis language. History references erase to the original Church list.
The reader is an immutable observation prefix; physical pages are supplied by
the host. All erasure statements below are conditional on that page identity. -/
namespace Father.Probability.Paged
open Lambda

def segment (read : Nat → Bool) (start : Nat) : Nat → BitSeq
  | 0 => []
  | n+1 => read start :: segment read (start+1) n

def foldBits : BitSeq → Term → Term → Term
  | [],nil,_ => nil
  | b::rest,nil,cons => .app (.app cons (churchBool b)) (foldBits rest nil cons)

theorem closed_subst (t : Term) (closed : Scoped 0 t) (s : Nat → Term) : subst s t = t :=
  subst_fixed t 0 s (by intro i h; omega) closed

theorem rename_fixed (t : Term) (n : Nat) (r : Nat → Nat)
    (fixed : ∀ i, i<n → r i=i) (closed : Scoped n t) : rename r t=t := by
  induction t generalizing n r with
  | var i => exact congrArg Term.var (fixed i closed)
  | app f a ihf iha => simp [rename,ihf n r fixed closed.1,iha n r fixed closed.2]
  | lam b ih =>
    have lifted : ∀ i, i<n+1 → liftRename r i=i := by
      intro i h; cases i with
      | zero => rfl
      | succ i => simp [liftRename,fixed i (by omega)]
    simp [rename,ih (n+1) (liftRename r) lifted closed]

theorem bool_closed (b : Bool) : Scoped 0 (churchBool b) := by cases b <;> decide
theorem bool_normal (b : Bool) : step (churchBool b)=none := by cases b <;> rfl

theorem rename_fold (bits : BitSeq) (nil cons : Term) (r : Nat → Nat) :
    rename r (foldBits bits nil cons)=foldBits bits (rename r nil) (rename r cons) := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [foldBits,rename,rename_fixed _ 0 r (by intro i h; omega) (bool_closed b),ih]

theorem subst_fold (bits : BitSeq) (nil cons : Term) (s : Nat → Term) :
    subst s (foldBits bits nil cons)=foldBits bits (subst s nil) (subst s cons) := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [foldBits,subst,closed_subst _ (bool_closed b),ih]

theorem subst_listBody (bits : BitSeq) (s : Nat → Term) :
    subst s (listBody bits)=foldBits bits (s 1) (s 0) := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [listBody,subst,closed_subst _ (bool_closed b),foldBits,ih]

inductive VTerm where
  | var (i : Nat)
  | lam (b : VTerm)
  | app (f a : VTerm)
  | data (start count : Nat)
  | fold (start count : Nat) (nil cons : VTerm)
  deriving Repr, BEq, DecidableEq

def embed : Term → VTerm
  | .var i => .var i
  | .lam b => .lam (embed b)
  | .app f a => .app (embed f) (embed a)

def erase (read : Nat → Bool) : VTerm → Term
  | .var i => .var i
  | .lam b => .lam (erase read b)
  | .app f a => .app (erase read f) (erase read a)
  | .data s n => .lam (.lam (listBody (segment read s n)))
  | .fold s n nil cons => foldBits (segment read s n) (erase read nil) (erase read cons)

theorem erase_embed (read : Nat → Bool) (t : Term) : erase read (embed t)=t := by
  induction t with
  | var => rfl
  | lam b ih => simp [embed,erase,ih]
  | app f a ihf iha => simp [embed,erase,ihf,iha]

def vrename (r : Nat → Nat) : VTerm → VTerm
  | .var i => .var (r i)
  | .lam b => .lam (vrename (liftRename r) b)
  | .app f a => .app (vrename r f) (vrename r a)
  | .data s n => .data s n
  | .fold s n nil cons => .fold s n (vrename r nil) (vrename r cons)

theorem erase_rename (read : Nat → Bool) (t : VTerm) (r : Nat → Nat) :
    erase read (vrename r t)=rename r (erase read t) := by
  induction t generalizing r with
  | var => rfl
  | lam b ih => simp [vrename,erase,rename,ih]
  | app f a ihf iha => simp [vrename,erase,rename,ihf,iha]
  | data s n =>
    exact (rename_fixed (.lam (.lam (listBody (segment read s n)))) 0 r
      (by intro i h; omega) (listBody_scoped _)).symm
  | fold s n nil cons ihn ihc => simp [vrename,erase,rename_fold,ihn,ihc]

def vlift (s : Nat → VTerm) : Nat → VTerm
  | 0 => .var 0
  | i+1 => vrename Nat.succ (s i)
def vsubst (s : Nat → VTerm) : VTerm → VTerm
  | .var i => s i
  | .lam b => .lam (vsubst (vlift s) b)
  | .app f a => .app (vsubst s f) (vsubst s a)
  | .data a n => .data a n
  | .fold a n nil cons => .fold a n (vsubst s nil) (vsubst s cons)

theorem erase_lift (read : Nat → Bool) (s : Nat → VTerm) :
    (fun i => erase read (vlift s i))=liftSubst (fun i => erase read (s i)) := by
  funext i; cases i <;> simp [vlift,liftSubst,erase,erase_rename]

theorem erase_subst (read : Nat → Bool) (t : VTerm) (s : Nat → VTerm) :
    erase read (vsubst s t)=subst (fun i => erase read (s i)) (erase read t) := by
  induction t generalizing s with
  | var => rfl
  | lam b ih => simp [vsubst,erase,subst,ih,erase_lift]
  | app f a ihf iha => simp [vsubst,erase,subst,ihf,iha]
  | data a n => exact (closed_subst (.lam (.lam (listBody (segment read a n)))) (listBody_scoped _) _).symm
  | fold a n nil cons ihn ihc => simp [vsubst,erase,subst_fold,ihn,ihc]

def vbeta (a : VTerm) : Nat → VTerm
  | 0 => a
  | i+1 => .var i

theorem erase_beta (read : Nat → Bool) (b a : VTerm) :
    erase read (vsubst (vbeta a) b)=instantiate (erase read b) (erase read a) := by
  rw [erase_subst]
  congr 1
  funext i; cases i <;> rfl

theorem data_application (read : Nat → Bool) (s n : Nat) (a : VTerm) :
    step (.app (erase read (.data s n)) (erase read a)) =
      some (erase read (.lam (.fold s n (vrename Nat.succ a) (.var 0)))) := by
  simp [erase,step,instantiate,subst,subst_listBody,liftSubst,betaSubst,erase_rename]

/- A page miss is a suspension, NEVER a normal form or a zero probability. -/
inductive Tick where
  | next (t : VTerm)
  | normal
  | page (offset : Nat)
  deriving Repr, BEq, DecidableEq

def Tick.map (f : VTerm → VTerm) : Tick → Tick
  | .next t => .next (f t)
  | .normal => .normal
  | .page n => .page n

def tick (read : Nat → Option Bool) : VTerm → Tick
  | .var _ => .normal
  | .data _ _ => .normal
  | .lam b => (tick read b).map VTerm.lam
  | .fold s 0 nil _ => .next nil
  | .fold _ (_+1) (.var _) (.var _) => .normal
  | .fold s (n+1) nil cons =>
      match read s with
      | none => .page s
      | some b => .next (.app (.app cons (embed (churchBool b))) (.fold (s+1) n nil cons))
  | .app (.lam b) a => .next (vsubst (vbeta a) b)
  | .app (.data s n) a => .next (.lam (.fold s n (vrename Nat.succ a) (.var 0)))
  | .app f a =>
      match tick read f with
      | .next next => .next (.app next a)
      | .page s => .page s
      | .normal => (tick read a).map (VTerm.app f)

def nodes : VTerm → Nat
  | .var _ | .data _ _ => 1
  | .lam b => 1+nodes b
  | .app f a | .fold _ _ f a => 1+nodes f+nodes a

theorem fold_vars_normal (bits : BitSeq) (n c : Nat) :
    step (foldBits bits (.var n) (.var c))=none := by
  induction bits with
  | nil => rfl
  | cons b rest ih => simp [foldBits,step,bool_normal,ih]

def IsLam : Term → Prop
  | .lam _ => True
  | _ => False

theorem step_app_function (f a next : Term) (notLam : ¬ IsLam f)
    (progress : step f=some next) : step (.app f a)=some (.app next a) := by
  cases f <;> simp_all [IsLam,step]

theorem step_app_argument (f a next : Term) (notLam : ¬ IsLam f)
    (normal : step f=none) (progress : step a=some next) :
    step (.app f a)=some (.app f next) := by
  cases f <;> simp_all [IsLam,step]

theorem step_app_normal (f a : Term) (notLam : ¬ IsLam f)
    (fn : step f=none) (an : step a=none) : step (.app f a)=none := by
  cases f <;> simp_all [IsLam,step]

def SoundTick (read : Nat → Bool) (t : VTerm) : Tick → Prop
  | .normal => step (erase read t)=none
  | .page _ => True
  | .next next => erase read t=erase read next ∨ step (erase read t)=some (erase read next)

theorem map_lam_sound (read : Nat → Bool) (b : VTerm) (result : Tick)
    (h : SoundTick read b result) : SoundTick read (.lam b) (result.map VTerm.lam) := by
  cases result with
  | normal => simpa [SoundTick,Tick.map,erase,step] using congrArg (Option.map Term.lam) h
  | page => trivial
  | next next =>
    obtain eq | actual := h
    · exact Or.inl (congrArg Term.lam eq)
    · exact Or.inr (by simpa [erase,step] using congrArg (Option.map Term.lam) actual)

theorem map_argument_sound (read : Nat → Bool) (f a : VTerm) (result : Tick)
    (notLam : ¬ IsLam (erase read f)) (fn : step (erase read f)=none)
    (h : SoundTick read a result) : SoundTick read (.app f a) (result.map (VTerm.app f)) := by
  cases result with
  | normal => exact step_app_normal _ _ notLam fn h
  | page => trivial
  | next next =>
    obtain eq | actual := h
    · exact Or.inl (congrArg (Term.app (erase read f)) eq)
    · exact Or.inr (step_app_argument _ _ _ notLam fn actual)

theorem app_sound (read : Nat → Bool) (pages : Nat → Option Bool) (f a : VTerm)
    (notLam : ¬ IsLam (erase read f))
    (fn : SoundTick read f (tick pages f)) (arg : SoundTick read a (tick pages a)) :
    SoundTick read (.app f a)
      (match tick pages f with
       | .next next => .next (.app next a)
       | .page n => .page n
       | .normal => (tick pages a).map (VTerm.app f)) := by
  cases h : tick pages f with
  | page => trivial
  | normal => exact map_argument_sound _ _ _ _ notLam (by simpa [h,SoundTick] using fn) arg
  | next next =>
    have prog : erase read f=erase read next ∨ step (erase read f)=some (erase read next) := by
      simpa [h,SoundTick] using fn
    obtain eq | actual := prog
    · exact Or.inl (congrArg (fun v => Term.app v (erase read a)) eq)
    · exact Or.inr (step_app_function _ _ _ notLam actual)

/-- Each virtual tick is either the identical expanded term, exactly one step
of the original deterministic evaluator, or a suspension. Page contents are
explicit premises, not an axiom asserting that an external cache is correct. -/
theorem tick_sound (read : Nat → Bool) (pages : Nat → Option Bool)
    (valid : ∀ i b, pages i=some b → read i=b) (t : VTerm) :
    SoundTick read t (tick pages t) := by
  induction t with
  | var => rfl
  | data s n =>
    simp [tick,SoundTick,erase,step,fold_vars_normal]
    have normal : step (listBody (segment read s n))=none := by
      have eq : listBody (segment read s n)=foldBits (segment read s n) (.var 1) (.var 0) := by
        induction segment read s n with
        | nil => rfl
        | cons b rest ih => simp [listBody,foldBits,ih]
      rw [eq]; exact fold_vars_normal _ _ _
    simp [normal]
  | lam b ih => exact map_lam_sound read b _ ih
  | fold s n nil cons ihn ihc =>
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases nil <;> cases cons <;> simp only [tick]
      all_goals first
        | exact fold_vars_normal _ _ _
        | (cases h : pages s with
           | none => trivial
           | some b =>
             apply Or.inl
             simp [erase,segment,foldBits,erase_embed,valid s b h])
  | app f a ihf iha =>
    cases f with
    | lam b => exact Or.inr (by simpa [tick,SoundTick,erase,step] using congrArg some (erase_beta read b a).symm)
    | data s n => exact Or.inr (data_application read s n a)
    | var i => exact app_sound read pages (.var i) a (by simp [erase,IsLam]) ihf iha
    | app f b => exact app_sound read pages (.app f b) a (by simp [erase,IsLam]) ihf iha
    | fold s n nil cons =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact app_sound read pages (.fold s (n+1) nil cons) a (by simp [erase,segment,foldBits,IsLam]) ihf iha

def input (p : Term) (contextLength precision : Nat) : VTerm :=
  .app (embed p) (.lam (.app (.app (.var 0) (.data 0 contextLength)) (embed (natData precision))))

theorem erase_input (read : Nat → Bool) (p : Term) (n precision : Nat) :
    erase read (input p n precision)=.app p (contextData (segment read 0 n) precision) := by
  simp [input,erase,erase_embed,contextData,pairData]

inductive DTrace : Term → Term → Prop
  | refl (t) : DTrace t t
  | cons {a b c} : step a=some b → DTrace b c → DTrace a c

theorem DTrace.trans {a b c : Term} (first : DTrace a b) (second : DTrace b c) : DTrace a c := by
  induction first with
  | refl => exact second
  | cons h rest ih => exact .cons h (ih second)

theorem tick_trace (read : Nat → Bool) (pages : Nat → Option Bool)
    (valid : ∀ i b, pages i=some b → read i=b) (a b : VTerm) (h : tick pages a=.next b) :
    DTrace (erase read a) (erase read b) := by
  have sound := tick_sound read pages valid a
  rw [h] at sound
  obtain eq | actual := sound
  · rw [eq]; exact .refl _
  · exact .cons actual (.refl _)

theorem DTrace.done {a b : Term} (trace : DTrace a b) (normal : step b=none) :
    ∃ budget, runFuel budget a=.done b := by
  induction trace with
  | refl => exact ⟨0,by simp [runFuel,normal]⟩
  | cons h rest ih =>
    obtain ⟨n,done⟩ := ih normal
    exact ⟨n+1,by simp [runFuel,h,done]⟩

inductive Halt where
  | done | fuel | size | page (offset : Nat)
  deriving Repr, BEq, DecidableEq
structure Result where
  term : VTerm
  halt : Halt
  ticks : Nat
  deriving Repr, BEq, DecidableEq

def run (pages : Nat → Option Bool) : Nat → Nat → VTerm → Result
  | 0,_,t => ⟨t,.fuel,0⟩
  | fuel+1,limit,t =>
      if nodes t>limit then ⟨t,.size,0⟩ else
      match tick pages t with
      | .normal => ⟨t,.done,0⟩
      | .page n => ⟨t,.page n,0⟩
      | .next next =>
        let result := run pages fuel limit next
        {result with ticks:=result.ticks+1}

theorem run_trace (read : Nat → Bool) (pages : Nat → Option Bool)
    (valid : ∀ i b, pages i=some b → read i=b) (fuel limit : Nat) (t : VTerm) :
    DTrace (erase read t) (erase read (run pages fuel limit t).term) := by
  induction fuel generalizing t with
  | zero => exact .refl _
  | succ fuel ih =>
    simp only [run]
    split
    · exact .refl _
    · cases h : tick pages t with
      | normal => exact .refl _
      | page => exact .refl _
      | next next => exact (tick_trace read pages valid t next h).trans (ih next)

theorem run_done_normal (read : Nat → Bool) (pages : Nat → Option Bool)
    (valid : ∀ i b, pages i=some b → read i=b) (fuel limit : Nat) (t : VTerm)
    (done : (run pages fuel limit t).halt=.done) :
    step (erase read (run pages fuel limit t).term)=none := by
  induction fuel generalizing t with
  | zero => simp [run] at done
  | succ fuel ih =>
    by_cases large : nodes t>limit
    · simp [run,large] at done
    · cases h : tick pages t with
      | normal => simpa [run,large,h,SoundTick] using tick_sound read pages valid t
      | page => simp [run,large,h] at done
      | next next =>
        have finished : (run pages fuel limit next).halt=.done := by simpa [run,large,h] using done
        simpa [run,large,h] using ih next finished

/-- A completed paged execution is the SAME normal form of the SAME original
deterministic evaluator, for some finite beta budget. This does not assume
termination and does not identify a physical page hash with its contents. -/
theorem run_done_original (read : Nat → Bool) (pages : Nat → Option Bool)
    (valid : ∀ i b, pages i=some b → read i=b) (fuel limit : Nat) (t : VTerm)
    (done : (run pages fuel limit t).halt=.done) :
    ∃ budget, runFuel budget (erase read t)=.done (erase read (run pages fuel limit t).term) :=
  (run_trace read pages valid fuel limit t).done (run_done_normal read pages valid fuel limit t done)

theorem resume_trace (read : Nat → Bool) (pageA pageB : Nat → Option Bool)
    (validA : ∀ i b, pageA i=some b → read i=b)
    (validB : ∀ i b, pageB i=some b → read i=b) (a b limit : Nat) (t : VTerm) :
    DTrace (erase read t)
      (erase read (run pageB b limit (run pageA a limit t).term).term) :=
  (run_trace read pageA validA a limit t).trans (run_trace read pageB validB b limit _)

def strip : VTerm → Option Term
  | .var i => some (.var i)
  | .lam b => (strip b).map Term.lam
  | .app f a => do pure (.app (← strip f) (← strip a))
  | .data _ _ | .fold _ _ _ _ => none

theorem strip_erases (read : Nat → Bool) (t : VTerm) (plain : Term) (h : strip t=some plain) :
    erase read t=plain := by
  induction t generalizing plain with
  | var i => simpa [strip,erase] using h
  | data | fold => simp [strip] at h
  | lam b ih =>
    cases hb : strip b with
    | none => simp [strip,hb] at h
    | some term => simp [strip,hb] at h; subst plain; simp [erase,ih term hb]
  | app f a ihf iha =>
    cases hf : strip f with
    | none => simp [strip,hf] at h
    | some fn =>
      cases ha : strip a with
      | none => simp [strip,hf,ha] at h
      | some arg => simp [strip,hf,ha] at h; subst plain; simp [erase,ihf fn hf,iha arg ha]

end Father.Probability.Paged
