import Father.Search.Composition

namespace Father.Bounded
open Language Composition

def Within (limits : Limits) (p : Expr) : Prop :=
  nodes p ≤ limits.maxNodes ∧ depth p ≤ limits.maxDepth ∧ codeLength p ≤ limits.maxCost

instance (limits : Limits) (p : Expr) : Decidable (Within limits p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

structure Candidate (atoms : List Expr) (limits : Limits) where
  program : Expr
  origin : Built atoms program
  bounded : Within limits program

structure Pool (atoms : List Expr) (limits : Limits) where
  candidates : List (Candidate atoms limits)
  size : Nat
  sized : candidates.length = size
  unique : (candidates.map Candidate.program).Nodup
  capped : size ≤ limits.maxProposals

def empty (atoms : List Expr) (limits : Limits) : Pool atoms limits :=
  ⟨[], 0, rfl, by simp, by simp⟩

def offer (pool : Pool atoms limits) (p : Expr) (origin : Built atoms p) : Pool atoms limits :=
  if bounded : Within limits p then
    if fresh : p ∉ pool.candidates.map Candidate.program then
      if room : pool.size < limits.maxProposals then
        ⟨⟨p, origin, bounded⟩ :: pool.candidates, pool.size+1,
          by simp [pool.sized],
          by simpa using List.nodup_cons.mpr ⟨fresh, pool.unique⟩,
          by omega⟩
      else pool
    else pool
  else pool

inductive Cursor (atoms : List Expr) (limits : Limits) where
  | seeds (remaining : List {p : Expr // p ∈ atoms})
  | pairs (base : Pool atoms limits) (left right : List (Candidate atoms limits))

structure Machine (atoms : List Expr) (limits : Limits) where
  pool : Pool atoms limits
  cursor : Cursor atoms limits
  generated : Nat := 0

inductive StopReason where
  | workCap | acceptedCap | saturated
  deriving Repr, BEq, DecidableEq

inductive Tick (atoms : List Expr) (limits : Limits) where
  | next (machine : Machine atoms limits)
  | done (reason : StopReason)

/-- One tick visits at most one seed/pair. It never constructs a Cartesian list.
Pairs rejected by arithmetic bounds do not allocate a seq AST. Frozen list cursors
allow O(1) advancement; subsequent sweeps cover newly admitted parents. -/
def tick (state : Machine atoms limits) : Tick atoms limits :=
  if state.pool.size ≥ limits.maxProposals then .done .acceptedCap
  else match state.cursor with
  | .seeds (p :: rest) =>
      .next ⟨offer state.pool p.val (.atom p.property), .seeds rest, state.generated + 1⟩
  | .seeds [] =>
      .next ⟨state.pool, .pairs state.pool state.pool.candidates state.pool.candidates, state.generated⟩
  | .pairs base [] _ =>
      if state.pool.size = base.size then .done .saturated
      else .next ⟨state.pool, .pairs state.pool state.pool.candidates state.pool.candidates, state.generated⟩
  | .pairs base (_ :: left) [] =>
      .next ⟨state.pool, .pairs base left base.candidates, state.generated⟩
  | .pairs base (a :: left) (b :: right) =>
      let cursor := Cursor.pairs base (a :: left) right
      if 1 + nodes a.program + nodes b.program ≤ limits.maxNodes ∧
          1 + max (depth a.program) (depth b.program) ≤ limits.maxDepth ∧
          1 + codeLength a.program + codeLength b.program ≤ limits.maxCost then
        let p := Expr.seq a.program b.program
        .next ⟨offer state.pool p (.seq a.origin b.origin), cursor, state.generated + 1⟩
      else .next ⟨state.pool, cursor, state.generated⟩

structure Result (atoms : List Expr) (limits : Limits) where
  machine : Machine atoms limits
  ticks : Nat
  reason : StopReason

def loop : Nat → Nat → Machine atoms limits → Result atoms limits
  | 0, used, state => ⟨state, used, .workCap⟩
  | fuel + 1, used, state =>
      match tick state with
      | .done reason => ⟨state, used+1, reason⟩
      | .next next => loop fuel (used+1) next

def run (fuel : Nat) (state : Machine atoms limits) : Result atoms limits := loop fuel 0 state

def generate (atoms : List Expr) (limits : Limits) (workCap : Nat) : Result atoms limits :=
  run workCap ⟨empty atoms limits, .seeds atoms.attach, 0⟩

theorem loop_work_bound (fuel used : Nat) (state : Machine atoms limits) :
    (loop fuel used state).ticks ≤ used + fuel := by
  induction fuel generalizing used state with
  | zero => simp [loop]
  | succ fuel ih =>
      simp only [loop]
      cases ht : tick state with
      | done reason => simp
      | next next =>
          simp only
          have bound := ih (used+1) next
          omega

theorem run_work_bound (fuel : Nat) (state : Machine atoms limits) :
    (run fuel state).ticks ≤ fuel := by simpa [run] using loop_work_bound fuel 0 state

theorem generated_work_bound (atoms : List Expr) (limits : Limits) (workCap : Nat) :
    (generate atoms limits workCap).ticks ≤ workCap := run_work_bound _ _

theorem result_origin (result : Result atoms limits) (candidate)
    (_member : candidate ∈ result.machine.pool.candidates) : Built atoms candidate.program :=
  candidate.origin

theorem result_budget (result : Result atoms limits) (candidate)
    (_member : candidate ∈ result.machine.pool.candidates) : Within limits candidate.program :=
  candidate.bounded

theorem result_unique (result : Result atoms limits) :
    (result.machine.pool.candidates.map Candidate.program).Nodup := result.machine.pool.unique

theorem result_count (result : Result atoms limits) :
    result.machine.pool.candidates.length ≤ limits.maxProposals := by
  rw [result.machine.pool.sized]
  exact result.machine.pool.capped

theorem stop_at_zero_work (state : Machine atoms limits) :
    run 0 state = ⟨state, 0, .workCap⟩ := rfl

end Father.Bounded
