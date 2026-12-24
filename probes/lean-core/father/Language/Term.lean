import Father.Core.Types

namespace Father.Lambda

inductive Term where
  | var (index : Nat)
  | lam (body : Term)
  | app (function argument : Term)
  deriving Repr, BEq, DecidableEq

open Term

def nodes : Term → Nat
  | .var _ => 1
  | .lam b => 1 + nodes b
  | .app f a => 1 + nodes f + nodes a

def Scoped : Nat → Term → Prop
  | n, .var i => i < n
  | n, .lam b => Scoped (n+1) b
  | n, .app f a => Scoped n f ∧ Scoped n a

def scopedDecidable : (n : Nat) → (t : Term) → Decidable (Scoped n t)
  | n, .var i => inferInstanceAs (Decidable (i < n))
  | n, .lam b => scopedDecidable (n+1) b
  | n, .app f a => @instDecidableAnd _ _ (scopedDecidable n f) (scopedDecidable n a)

instance (n : Nat) (t : Term) : Decidable (Scoped n t) := scopedDecidable n t

def liftRename (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

def rename (ρ : Nat → Nat) : Term → Term
  | .var i => .var (ρ i)
  | .lam b => .lam (rename (liftRename ρ) b)
  | .app f a => .app (rename ρ f) (rename ρ a)

/-- Parallel substitution lifts the replacement under each binder. -/
def liftSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i+1 => rename Nat.succ (σ i)

def subst (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .lam b => .lam (subst (liftSubst σ) b)
  | .app f a => .app (subst σ f) (subst σ a)

def betaSubst (argument : Term) : Nat → Term
  | 0 => argument
  | i+1 => .var i

def instantiate (body argument : Term) : Term := subst (betaSubst argument) body

theorem rename_scoped (t : Term) (ρ : Nat → Nat) (n m : Nat)
    (valid : ∀ i, i < n → ρ i < m) (scopeOK : Scoped n t) : Scoped m (rename ρ t) := by
  induction t generalizing ρ n m with
  | var i => exact valid i scopeOK
  | lam b ih =>
    apply ih (liftRename ρ) (n+1) (m+1) _ scopeOK
    intro i bound
    cases i with
    | zero => simp [liftRename]
    | succ i => simp only [liftRename]; have := valid i (by omega); omega
  | app f a ihf iha => exact ⟨ihf ρ n m valid scopeOK.1, iha ρ n m valid scopeOK.2⟩

theorem nodes_rename (t : Term) (ρ : Nat → Nat) : nodes (rename ρ t) = nodes t := by
  induction t generalizing ρ with
  | var => rfl
  | lam b ih => simp [rename,nodes,ih]
  | app f a ihf iha => simp [rename,nodes,ihf,iha]

theorem subst_scoped (t : Term) (σ : Nat → Term) (n m : Nat)
    (valid : ∀ i, i < n → Scoped m (σ i)) (scopeOK : Scoped n t) :
    Scoped m (subst σ t) := by
  induction t generalizing σ n m with
  | var i => exact valid i scopeOK
  | lam b ih =>
    apply ih (liftSubst σ) (n+1) (m+1) _ scopeOK
    intro i bound
    cases i with
    | zero => simp [liftSubst,Scoped]
    | succ i =>
      exact rename_scoped (σ i) Nat.succ m (m+1) (by intro j h; omega)
        (valid i (by omega))
  | app f a ihf iha => exact ⟨ihf σ n m valid scopeOK.1, iha σ n m valid scopeOK.2⟩

theorem instantiate_scoped (body argument : Term) (n : Nat)
    (bodyScoped : Scoped (n+1) body) (argScoped : Scoped n argument) :
    Scoped n (instantiate body argument) := by
  apply subst_scoped body (betaSubst argument) (n+1) n _ bodyScoped
  intro i bound
  cases i with
  | zero => exact argScoped
  | succ i => change i < n; omega

/-- Ordinary contextual beta reduction, independent of the chosen strategy. -/
inductive Reduct : Term → Term → Prop
  | beta (body argument) : Reduct (.app (.lam body) argument) (instantiate body argument)
  | lam {a b} : Reduct a b → Reduct (.lam a) (.lam b)
  | function {a b} (argument) : Reduct a b → Reduct (.app a argument) (.app b argument)
  | argument (function) {a b} : Reduct a b → Reduct (.app function a) (.app function b)

/-- Deterministic full leftmost-outermost reduction, including under lambdas. -/
def step : Term → Option Term
  | .var _ => none
  | .lam b => (step b).map .lam
  | .app (.lam b) a => some (instantiate b a)
  | .app f a => match step f with
    | some next => some (.app next a)
    | none => (step a).map (.app f)

theorem step_sound (t next : Term) (given : step t = some next) : Reduct t next := by
  induction t generalizing next with
  | var i => simp [step] at given
  | lam b ih =>
    simp only [step] at given
    cases h : step b with
    | none => simp [h] at given
    | some v => simp [h] at given; subst next; exact .lam (ih v h)
  | app f a ihf iha =>
    cases f with
    | lam b => simp only [step,Option.some.injEq] at given; subst next; exact .beta b a
    | var i =>
      simp only [step] at given
      cases h : step a with
      | none => simp [h] at given
      | some v => simp [h] at given; subst next; exact .argument _ (iha v h)
    | app f b =>
      simp only [step] at given
      cases h : step (.app f b) with
      | some v => simp [h] at given; subst next; exact .function _ (ihf v h)
      | none =>
        simp only [h] at given
        cases ha : step a with
        | none => simp [ha] at given
        | some v => simp [ha] at given; subst next; exact .argument _ (iha v ha)

theorem reduct_scoped {t next : Term} (reduction : Reduct t next) (n : Nat)
    (scopeOK : Scoped n t) : Scoped n next := by
  induction reduction generalizing n with
  | beta body arg => exact instantiate_scoped body arg n scopeOK.1 scopeOK.2
  | lam _ ih => exact ih (n+1) scopeOK
  | function arg _ ih => exact ⟨ih n scopeOK.1,scopeOK.2⟩
  | argument f _ ih => exact ⟨scopeOK.1,ih n scopeOK.2⟩

theorem step_none_normal (t : Term) (stuck : step t = none) : ∀ u, ¬ Reduct t u := by
  intro u reduction
  induction reduction with
  | beta => simp [step] at stuck
  | @lam a b r ih =>
    have h : step a = none := by simpa [step] using stuck
    exact ih h
  | @function a b arg r ih =>
    cases a with
    | lam body => simp [step] at stuck
    | var i => exact ih rfl
    | app f x =>
      cases h : step (.app f x) with
      | some v => simp [step,h] at stuck
      | none => exact ih h
  | @argument f a b r ih =>
    cases f with
    | lam body => simp [step] at stuck
    | var i => exact ih (by simpa [step] using stuck)
    | app f x =>
      cases h : step (.app f x) with
      | some v => simp [step,h] at stuck
      | none => exact ih (by simpa [step,h] using stuck)

inductive Steps : Term → Term → Prop
  | refl (t) : Steps t t
  | cons {a b c} : Reduct a b → Steps b c → Steps a c

inductive Outcome where
  | done (term : Term)
  | incomplete (term : Term)
  deriving Repr, BEq, DecidableEq

def Outcome.term : Outcome → Term
  | .done t | .incomplete t => t

def runFuel : Nat → Term → Outcome
  | 0,t => match step t with | none => .done t | some _ => .incomplete t
  | fuel+1,t => match step t with | none => .done t | some u => runFuel fuel u

theorem run_reachable (fuel : Nat) (t : Term) : Steps t (runFuel fuel t).term := by
  induction fuel generalizing t with
  | zero => cases h : step t <;> simp [runFuel,h,Outcome.term]; all_goals exact .refl _
  | succ fuel ih =>
    cases h : step t with
    | none => simpa [runFuel,h,Outcome.term] using Steps.refl t
    | some u => simpa [runFuel,h] using Steps.cons (step_sound t u h) (ih u)

theorem done_normal (fuel : Nat) (t result : Term) (done : runFuel fuel t = .done result) :
    ∀ u, ¬ Reduct result u := by
  induction fuel generalizing t with
  | zero =>
    cases h : step t with
    | none => simp [runFuel,h] at done; subst result; exact step_none_normal t h
    | some u => simp [runFuel,h] at done
  | succ fuel ih =>
    cases h : step t with
    | none => simp [runFuel,h] at done; subst result; exact step_none_normal t h
    | some u => exact ih u (by simpa [runFuel,h] using done)

theorem steps_scoped {a b : Term} (trace : Steps a b) (n : Nat) (valid : Scoped n a) :
    Scoped n b := by
  induction trace with
  | refl => exact valid
  | cons r _ ih => exact ih (reduct_scoped r n valid)

theorem run_scoped (fuel n : Nat) (t : Term) (valid : Scoped n t) :
    Scoped n (runFuel fuel t).term := steps_scoped (run_reachable fuel t) n valid

def omegaHalf : Term := .lam (.app (.var 0) (.var 0))
def omega : Term := .app omegaHalf omegaHalf

theorem omega_step : step omega = some omega := rfl

theorem omega_incomplete (fuel : Nat) : runFuel fuel omega = .incomplete omega := by
  induction fuel with
  | zero => simp [runFuel,omega_step]
  | succ fuel ih => simpa [runFuel,omega_step] using ih

end Father.Lambda
