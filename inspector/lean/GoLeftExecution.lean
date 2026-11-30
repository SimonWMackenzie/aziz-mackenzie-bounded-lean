import GoLeftSolvent
namespace AzizMackenzie.GoLeftPhysical
open Set GoLeftControl Target Physical SuffixCut MeasureTheory
variable {n : ℕ} {J : Type*} [DecidableEq J] {s : Snapshots J (Fin n) ℝ}
variable (t : Tables J n) (p : Profile n) (measured : s.Measured p.μ)
variable (short : ∃ k, (s.extractors k).length < n-1)

/-- A terminal record retains the actual live rows, depths, bank and final
exchange immediately preceding the last freeze. -/
def Terminal (extra : Ledger J n → (Fin n → ℕ) → Prop) (k : Fin n) (finalState : Ledger J n) : Prop :=
  ∃ (before : Ledger J n) (d : Fin n → ℕ) (oldHolder : Equiv.Perm (Fin n))
    (r : Round (rotationOrders s short) oldHolder d),
    r.eligible k ∧ d k = (s.extractors k).length ∧
    (∀ i, d i ≤ (s.extractors i).length) ∧ Released (rotationOrders s short) oldHolder d ∧
    before.live.card = GoLeft.stock (unused d) ∧ Accounted p measured (before.view d) ∧ extra before d ∧
    finalState = t.freeze (rotationOrders s short) d r.after before ∅ before.live ∅ none (fun _ => [])

theorem Tables.runPlan_accounted (corr : Corresponds t s p) (sep : SeparatedRows s)
    {b q : ℕ} (child : (m : ℕ) → 0 < m → m < n → Program m q)
    (good : ∀ m pos hm (v : Profile m), Verified v (child m pos hm))
    (extra : Ledger J n → (Fin n → ℕ) → Prop)
    (maintain : ∀ {state : Ledger J n} {deps : Fin n → ℕ} (turn : Turn s (state.view deps))
      (al : Allocation (deps turn.label+1)),
      Accounted p measured (state.view deps) → extra state deps →
      Main.Division (pool (turn.exactPlan p.μ).secondSet (fun j => s.strip j turn.label (deps turn.label))) (fun i => piece (al i)) →
      Main.EnvyFree (fun i => p.μ (turn.players i)) (fun i => piece (al i)) →
      extra (turn.commit t al) (advance deps turn.label))
    (next : Fin n → Ledger J n → Program n b)
    (post : ∀ k out, Terminal t p measured short extra k out → Verified p (next k out))
    {d : Fin n → ℕ} {who : Equiv.Perm (Fin n)} (plan : Plan (rotationOrders s short) who d)
    (old : Ledger J n) (size : old.live.card = GoLeft.stock (unused d))
    (bound : ∀ k, d k ≤ (s.extractors k).length) (released : Released (rotationOrders s short) who d)
    (inv : Accounted p measured (old.view d)) (tracked : extra old d) :
    Verified p (t.runPlan (rotationOrders s short) child next plan old size bound) := by
  induction plan generalizing old with
  | separate r k eligible empty =>
    exact post _ _ ⟨old,_,_,r,eligible,empty,bound,released,size,inv,tracked,rfl⟩
  | @attach who d r k eligible pending rest ih =>
    let turn : Turn s (old.view d) := ⟨short,who,released,bound,size,r,k,eligible,pending k eligible⟩
    have small : d k+1 < n := by have := eligible.2; omega
    let resume := fun al : Allocation (d k+1) => t.runPlan (rotationOrders s short) child next rest
      (turn.commit t al) (turn.commit_size t al) (Tables.advanceBound _ bound k (pending k eligible))
    change Verified p (t.pay turn resume (child _ (Nat.zero_lt_succ _) small))
    apply t.pay_ok turn corr sep resume _ (good _ (Nat.zero_lt_succ _) small)
    intro al div ef
    exact ih (turn.commit t al) (turn.commit_size t al) (Tables.advanceBound _ bound k (pending k eligible))
      (released_advance (r.released released bound) k)
      (turn.commit_accounted p t measured corr sep inv al div ef) (maintain turn al inv tracked div ef)

end AzizMackenzie.GoLeftPhysical




