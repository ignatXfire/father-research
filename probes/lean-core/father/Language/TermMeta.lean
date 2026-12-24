import Father.Language.TermExecution

namespace Father.Lambda

theorem liftRename_id : liftRename id = id := by
  funext i; cases i <;> rfl

theorem rename_id (t : Term) : rename id t = t := by
  induction t with
  | var => rfl
  | lam b ih => simp [rename,liftRename_id,ih]
  | app f a ihf iha => simp [rename,ihf,iha]

theorem liftRename_comp (ρ σ : Nat → Nat) :
    (fun i => liftRename ρ (liftRename σ i)) = liftRename (fun i => ρ (σ i)) := by
  funext i; cases i <;> rfl

theorem rename_comp (t : Term) (ρ σ : Nat → Nat) :
    rename ρ (rename σ t) = rename (fun i => ρ (σ i)) t := by
  induction t generalizing ρ σ with
  | var => rfl
  | lam b ih => simp [rename,ih,liftRename_comp]
  | app f a ihf iha => simp [rename,ihf,iha]

theorem liftSubst_var : liftSubst Term.var = Term.var := by
  funext i; cases i <;> rfl

theorem subst_identity (t : Term) : subst Term.var t = t := by
  induction t with
  | var => rfl
  | lam b ih => simp [subst,liftSubst_var,ih]
  | app f a ihf iha => simp [subst,ihf,iha]

theorem nodes_positive (t : Term) : 0 < nodes t := by
  cases t <;> simp [nodes] <;> omega

theorem nodes_subst_bound (t : Term) (σ : Nat → Term) (maximum : Nat)
    (positive : 0 < maximum) (bound : ∀ i, nodes (σ i) ≤ maximum) :
    nodes (subst σ t) ≤ nodes t * maximum := by
  induction t generalizing σ with
  | var i => simpa [subst,nodes] using bound i
  | lam b ih =>
    have lifted : ∀ i, nodes (liftSubst σ i) ≤ maximum := by
      intro i; cases i with
      | zero => simp [liftSubst,nodes]; omega
      | succ i => simpa [liftSubst,nodes_rename] using bound i
    have result := ih (liftSubst σ) lifted
    simp only [subst,nodes,Nat.add_mul] at result ⊢
    omega
  | app f a ihf iha =>
    have first := ihf σ bound
    have second := iha σ bound
    simp only [subst,nodes,Nat.add_mul]
    omega

theorem instantiate_nodes_bound (body argument : Term) :
    nodes (instantiate body argument) ≤ nodes body * nodes argument := by
  apply nodes_subst_bound body (betaSubst argument) (nodes argument) (nodes_positive argument)
  intro i; cases i with
  | zero => exact Nat.le_refl _
  | succ i => simp [betaSubst,nodes]; exact nodes_positive argument

/-- A single beta/context step can grow syntax quadratically, even though the
language has only three constructors. This is an AST-node bound, not a byte/RSS bound. -/
theorem reduction_nodes_bound {a b : Term} (reduction : Reduct a b) :
    nodes b ≤ nodes a * nodes a := by
  induction reduction with
  | beta body arg =>
    have bound := instantiate_nodes_bound body arg
    simp only [nodes,Nat.mul_add,Nat.add_mul]
    omega
  | @lam a b r ih =>
    simp only [nodes,Nat.mul_add,Nat.add_mul]
    omega
  | @function a b arg r ih =>
    simp only [nodes,Nat.mul_add,Nat.add_mul]
    omega
  | @argument f a b r ih =>
    simp only [nodes,Nat.mul_add,Nat.add_mul]
    omega

end Father.Lambda
