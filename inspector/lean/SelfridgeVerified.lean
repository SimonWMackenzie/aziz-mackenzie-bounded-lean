import SelfridgeAlloc
import SelfridgeScraps
import SelfridgeChoiceProof

/-! The complete three-agent base case, including all admissible Cut replies. -/

namespace AzizMackenzie.Selfridge
open AzizMackenzie.Target MeasureTheory

/-- Increasing a decision tree's budget leaves the questions, legal
answers and allocation at every leaf unchanged. -/
def extendBudget {n : ℕ} (extra : ℕ) {k : ℕ} : Program n k → Program n (extra+k)
  | .done a => .done a
  | .eval i a b next => .eval i a b (fun t => extendBudget extra (next t))
  | .cut i a t next => .cut i a t (fun x => extendBudget extra (next x))

theorem extendBudget_ok {n k : ℕ} (v : Profile n) (extra : ℕ) (p : Program n k)
    (h : Verified v p) : Verified v (extendBudget extra p) := by
  induction p with
  | done => exact h
  | eval i a b next ih => exact ⟨h.1, ih _ h.2⟩
  | cut i a t next ih => exact ⟨h.1, fun x hx => ih x (h.2 x hx)⟩

theorem threeAgent_ok (v : Profile 3) : Verified v threeAgent := by
  classical
  letI (i : Fin 3) := v.finite i
  unfold threeAgent
  apply thirds_ok v 0 Block.whole _ Block.whole_legal
  intro x y hax hxy hyb hx hy hz
  let p : Three Block :=
    ⟨Block.whole.left x, (Block.whole.right x).left y, (Block.whole.right x).right y⟩
  have valid : Legal3 p := ⟨hax,hxy,hyb⟩
  apply readThree_ok v 1 p _ valid
  let scores := p.map (fun b => b.mass (v.μ 1))
  let o := descending scores
  let q := o.apply p
  have hsort := descending_sorted scores
  change (o.apply scores).third ≤ (o.apply scores).second ∧
    (o.apply scores).second ≤ (o.apply scores).first at hsort
  have hscore : o.apply scores = q.map (fun b => b.mass (v.μ 1)) :=
    apply_map o _ p
  rw [hscore] at hsort
  change q.third.mass (v.μ 1) ≤ q.second.mass (v.μ 1) ∧
    q.second.mass (v.μ 1) ≤ q.first.mass (v.μ 1) at hsort
  have hq := legal_order o p valid
  change Legal3 q at hq
  have eqs := equal_order o p (fun b => b.mass (v.μ 0))
    (Block.whole.mass (v.μ 0)/3) hx hy hz
  apply boundedCut_ok v 1 q.first _ _ hq.1
  · change 0 ≤ (o.apply scores).second
    rw [hscore]
    exact measureReal_nonneg
  · change (o.apply scores).second ≤ q.first.mass (v.μ 1)
    rw [hscore]
    exact hsort.2
  intro z haz hzb he
  change (q.first.left z).mass (v.μ 1) = (o.apply scores).second at he
  rw [hscore] at he
  let labels : Three Block := ⟨q.first.left z,q.second,q.third⟩
  apply readThree_ok v 2 labels _ ⟨haz,hq.2.1,hq.2.2⟩
  let pick := best (labels.map (fun b => b.mass (v.μ 2)))
  let pool := q.first.right z
  have hqdiv : Main.Division cake (fun i => (q.atIdx i).pts) :=
    order_division p o (ThirdsDivision Block.whole x y hax hxy hyb)
  obtain ⟨hm,sep,cover⟩ := mainTrimDiv q pick z hqdiv haz hzb
  have hsum := q.first.sum_mass (v.μ 0) z haz hzb
  have hpiece : labels.first.mass (v.μ 0) + pool.mass (v.μ 0) = labels.second.mass (v.μ 0) :=
    hsum.trans (eqs.1.trans eqs.2.1.symm)
  obtain ⟨hbest,hdiv,htrim⟩ := main_choices_ok v labels pool he hsort.1
    (eqs.2.1.trans eqs.2.2.symm) hpiece
  exact shareSurplus_ok v pick (mainByRole pick labels) pool (cake \ pool.pts)
    hzb hm sep cover hbest hdiv htrim

/-- Every legal run of the physical Selfridge--Conway query tree terminates
with an exact, disjoint, envy-free division of the entire interval. -/
theorem threeAgent_runs (v : Profile 3) :
    (∃ k out, Runs v threeAgent k out) ∧
    ∀ k out, Runs v threeAgent k out → k ≤ 18 ∧ IsAllocation v.μ out := by
  have ok := threeAgent_ok v
  exact ⟨run_exists v _ ok, fun _ _ h => run_correct h ok⟩


private theorem eighteen_le_bound (n : ℕ) (hn : 3 ≤ n) : 18 ≤ Target.bound n := by
  have hpos : 0 < n := by omega
  have top (k : ℕ) (hk : 0 < k) : 3 ≤ n ^ k :=
    calc
      3 ≤ n := hn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ k := Nat.pow_le_pow_right hpos hk
  change 18 ≤ n ^ (n ^ (n ^ (n ^ (n ^ n))))
  calc
    18 ≤ 3 ^ 3 := by decide
    _ ≤ n ^ 3 := Nat.pow_le_pow_left hn _
    _ ≤ n ^ (n ^ (n ^ (n ^ (n ^ n)))) := Nat.pow_le_pow_right hpos (top _ (pow_pos hpos _))

theorem three_budget : 18 ≤ Target.bound 3 := eighteen_le_bound 3 (by decide)

/-- Pad the program symbolically, so the kernel does not evaluate the tower. -/
noncomputable def threePadded (k : ℕ) (h : 18 ≤ k) : Program 3 k :=
  (Nat.sub_add_cancel h) ▸ extendBudget (k - 18) threeAgent

theorem threePadded_ok (v : Profile 3) (k : ℕ) (h : 18 ≤ k) : Verified v (threePadded k h) := by
  have transport {k l : ℕ} (eq : k = l) (p : Program 3 k) (hv : Verified v p) :
      Verified v (eq ▸ p) := by subst l; exact hv
  exact transport (Nat.sub_add_cancel h) _ (extendBudget_ok v _ threeAgent (threeAgent_ok v))

attribute [local irreducible] Target.bound Target.Verified threePadded

/-- A concrete decision tree at the paper's three-agent budget. -/
noncomputable def threeAtBudget : Program 3 (Target.bound 3) := threePadded _ three_budget

theorem threeAtBudget_ok (v : Profile 3) : Verified v threeAtBudget := by
  unfold threeAtBudget
  exact threePadded_ok v (Target.bound 3) three_budget

end AzizMackenzie.Selfridge
