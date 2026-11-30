import ResidueQueries
import SelfridgeVerified

/-! Run a bounded query tree on a disconnected residue. A virtual Eval uses
two cumulative values. A positive virtual Cut uses one cumulative value and
one cumulative cut. Local arithmetic and scans of cached rows cost no queries. -/
namespace AzizMackenzie.ResidueLift
open Target MeasureTheory

private theorem cast_verified {n j k} (v : Profile n) (h : j = k) (p : Program n j) :
    Verified v p → Verified v (h ▸ p) := by cases h; exact id

private def addTwo {n k b} (p : Program n (k*2+b+1+1)) : Program n ((k+1)*2+b) :=
  (by omega : k*2+b+1+1 = (k+1)*2+b) ▸ p

private theorem addTwo_ok {n k b} (v : Profile n) (p : Program n (k*2+b+1+1)) :
    Verified v p → Verified v (addTwo p) := cast_verified v _ p

private def fill {n k} (p : Program n k) : Program n (k+1) :=
  (Nat.add_comm 1 k) ▸ CompileTrim.liftBy 1 p

private theorem fill_ok {n k} (v : Profile n) (p : Program n k) (ok : Verified v p) :
    Verified v (fill p) := cast_verified v _ _ (CompileTrim.liftBy_ok _ _ _ ok)

noncomputable def runOn {n m b : ℕ} (who : Fin m → Fin n) (rs : List (Row n))
    (next : Allocation m → Program n b) : {k : ℕ} → Program m k → Program n (k*2+b)
  | k, .done out => CompileTrim.liftBy (k*2) (next (fun i => intersect (out i) (cells rs)))
  | _+1, .eval i a z tail =>
    addTwo (readPrefix (who i) a rs (fun l => readPrefix (who i) z rs (fun r =>
      runOn who rs next (tail (r-l)))))
  | _+1, .cut i a t tail =>
    addTwo (readPrefix (who i) a rs (fun l => if t ≤ 0 then fill (runOn who rs next (tail a))
      else locate (who i) rs (l+t) (fun y => runOn who rs next (tail y))))

/-- The physical continuation receives a disjoint, complete, envy-free
division of precisely the specified residue, for the specified agents. -/
theorem runOn_ok {n m b k : ℕ} (v : Profile n) (who : Fin m → Fin n) (rs : List (Row n))
    (valid : Sound v rs) (next : Allocation m → Program n b)
    (post : ∀ alloc : Allocation m,
      Main.Division (region rs) (fun i => piece (alloc i)) →
      Main.EnvyFree (fun i => v.μ (who i)) (fun i => piece (alloc i)) → Verified v (next alloc))
    (p : Program m k) (ok : Verified (restricted v who (region rs)) p) :
    Verified v (runOn who rs next p) := by
  induction p with
  | done alloc =>
    obtain ⟨div,ef⟩ := project_allocation v who (cells rs) alloc ok
    exact CompileTrim.liftBy_ok _ _ _ (post _ div ef)
  | eval i a z tail ih =>
    apply addTwo_ok
    apply prefix_ok v (who i) a rs valid
    apply prefix_ok v (who i) z rs valid
    apply ih
    rw [← interval_as_difference v who i rs ok.1]
    exact ok.2
  | cut i a t tail ih =>
    obtain ⟨⟨z,az,zt⟩, legal⟩ := ok
    apply addTwo_ok
    apply prefix_ok v (who i) a rs valid
    rw [interval_as_difference v who i rs az] at zt
    have mono := massTo_mono v (who i) rs
    have nonneg : 0 ≤ t := by rw [← zt]; exact sub_nonneg.mpr (mono az)
    by_cases zero : t ≤ 0
    · rw [if_pos zero]
      apply fill_ok
      apply ih
      apply legal
      refine ⟨le_rfl, ?_⟩
      rw [interval_as_difference v who i rs le_rfl, sub_self]
      exact le_antisymm nonneg zero
    · rw [if_neg zero]
      have m0 : 0 ≤ massTo v (who i) rs a := measureReal_nonneg
      apply locate_ok v (who i) rs valid _ (by linarith)
      · have fin := mono (show z ≤ finish from z.property.2)
        linarith
      · intro y hy
        have ay : a ≤ y := by
          by_contra! before
          have le := mono before.le
          linarith
        apply ih
        apply legal
        refine ⟨ay, ?_⟩
        rw [interval_as_difference v who i rs ay, hy]
        ring

/-- Selfridge--Conway on any measured, ordered disconnected residue uses at
most 36 physical queries, for the three agents identified by the embedding. -/
theorem three_on_residue {n b : ℕ} (v : Profile n) (who : Fin 3 → Fin n)
    (rs : List (Row n)) (valid : Sound v rs) (next : Allocation 3 → Program n b)
    (post : ∀ alloc : Allocation 3,
      Main.Division (region rs) (fun i => piece (alloc i)) →
      Main.EnvyFree (fun i => v.μ (who i)) (fun i => piece (alloc i)) → Verified v (next alloc)) :
    Verified v (runOn who rs next Selfridge.threeAgent) :=
  runOn_ok v who rs valid next post _ (Selfridge.threeAgent_ok _)

end AzizMackenzie.ResidueLift

