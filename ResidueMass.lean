import ResidueLift
import SelfridgeBlocks
import PhysicalTarget

/-! Prefix values for an ordered, measured list of physical cells. Only a
single component can contain a point strictly between its endpoints. -/
namespace AzizMackenzie.ResidueLift
open Set MeasureTheory Target Selfridge

structure Row (n : ℕ) extends Block where
  cached : Fin n → ℝ

def cells {n} (rows : List (Row n)) := rows.map (fun r => r.toBlock.cell)
def region {n} (rows : List (Row n)) := piece (cells rows)

structure Sound {n : ℕ} (v : Profile n) (rs : List (Row n)) : Prop where
  legal : ∀ r ∈ rs, r.toBlock.Legal
  cache : ∀ r ∈ rs, ∀ i, r.cached i = r.toBlock.mass (v.μ i)
  ordered : rs.Pairwise (fun q r => q.b ≤ r.a)

theorem Sound.tail {n} {v : Profile n} {r : Row n} {rs} (h : Sound v (r :: rs)) : Sound v rs :=
  ⟨fun q hq => h.legal q (List.mem_cons_of_mem _ hq),
   fun q hq => h.cache q (List.mem_cons_of_mem _ hq), h.ordered.tail⟩

private theorem block_bounds (b : Block) {x : ℝ} (hx : x ∈ b.pts) :
    b.a.val ≤ x ∧ x ≤ b.b.val := by
  rw [b.pts_eq] at hx
  split at hx
  · exact hx
  · exact ⟨hx.1.le,hx.2⟩

theorem region_iff {n} (rs : List (Row n)) (x : ℝ) :
    x ∈ region rs ↔ ∃ r ∈ rs, x ∈ r.toBlock.pts := by
  induction rs with
  | nil => simp [region, cells, piece]
  | cons r rs ih =>
    change (x ∈ r.toBlock.pts ∨ x ∈ region rs) ↔ _
    rw [ih]
    simp

private theorem above_tail {n} {v : Profile n} {r : Row n} {rs} (h : Sound v (r::rs))
    {x : ℝ} (hx : x ∈ region rs) : r.b.val ≤ x := by
  obtain ⟨q,hq,hx⟩ := (region_iff _ _).mp hx
  exact le_trans ((List.pairwise_cons.mp h.ordered).1 q hq) (block_bounds _ hx).1

def prefixSet {n} (rs : List (Row n)) (x : Point) := Icc (0:ℝ) x.val ∩ region rs
noncomputable def massTo {n} (v : Profile n) (i : Fin n) (rs : List (Row n)) (x : Point) :=
  (v.μ i).real (prefixSet rs x)

theorem massTo_nil {n} (v : Profile n) (i : Fin n) (x : Point) : massTo v i [] x = 0 := by
  simp [massTo, prefixSet, region, cells, piece]

private theorem zero_of_subset_singleton (μ : Measure ℝ) [NoAtoms μ] (s : Set ℝ)
    (x : ℝ) (h : s ⊆ {x}) : μ.real s = 0 := by
  have hz := measure_mono_null h (measure_singleton x : μ {x} = 0)
  simp [measureReal_def, hz]

theorem massTo_before {n} (v : Profile n) (i : Fin n) {r : Row n} {rs}
    (h : Sound v (r::rs)) {x : Point} (hx : x ≤ r.a) : massTo v i (r::rs) x = 0 := by
  letI := v.atomless i
  apply zero_of_subset_singleton (v.μ i) _ r.a.val
  rintro z ⟨hz,hm⟩
  change z ∈ r.toBlock.pts ∪ region rs at hm
  have ha : r.a.val ≤ z := hm.elim (fun e => (block_bounds _ e).1)
    (fun e => le_trans (h.legal r (by simp)) (above_tail h e))
  exact le_antisymm ((hz.2.trans (show x.val ≤ r.a.val from hx))) ha

private theorem prefix_cons {n} (r : Row n) (rs) (x : Point) :
    prefixSet (r::rs) x = (Icc (0:ℝ) x.val ∩ r.toBlock.pts) ∪ prefixSet rs x :=
  inter_union_distrib_left _ _ _

theorem massTo_after {n} (v : Profile n) (i : Fin n) {r : Row n} {rs}
    (h : Sound v (r::rs)) {x : Point} (hx : r.b ≤ x) :
    massTo v i (r::rs) x = r.cached i + massTo v i rs x := by
  letI := v.finite i
  letI := v.atomless i
  have inside : r.toBlock.pts ⊆ Icc (0:ℝ) x.val := fun z hz =>
    let b := block_bounds _ hz
    ⟨r.a.property.1.trans b.1,b.2.trans hx⟩
  have hd : AEDisjoint (v.μ i) r.toBlock.pts (prefixSet rs x) := by
    apply measure_mono_null (t := {r.b.val}) _ (measure_singleton _)
    rintro z ⟨hz,hr⟩
    exact le_antisymm (block_bounds _ hz).2 (above_tail h hr.2)
  have meas : MeasurableSet (prefixSet rs x) :=
    measurableSet_Icc.inter (measurable_piece (cells rs))
  rw [massTo, prefix_cons, inter_eq_right.mpr inside, measureReal_union₀ meas.nullMeasurableSet hd,
    h.cache r (by simp)]
  rfl

theorem massTo_inside {n} (v : Profile n) (i : Fin n) {r : Row n} {rs}
    (h : Sound v (r::rs)) {x : Point} (_ha : r.a ≤ x) (hb : x < r.b) :
    massTo v i (r::rs) x = value (v.μ i) r.a x := by
  letI := v.atomless i
  have empty : prefixSet rs x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hx,hr⟩
    exact (not_le_of_gt hb) ((above_tail h hr).trans hx.2)
  rw [massTo, prefix_cons, empty, union_empty, Block.pts_eq]
  have xa := x.property.1
  have aa := r.a.property.1
  have xb : x.val ≤ r.b.val := hb.le
  split
  · have eq : Icc (0 : ℝ) x.val ∩ Icc r.a.val r.b.val = Icc r.a.val x.val := by
      ext z; simp only [mem_inter_iff, mem_Icc]; grind
    rw [eq]; rfl
  · have eq : Icc (0 : ℝ) x.val ∩ Ioc r.a.val r.b.val = Ioc r.a.val x.val := by
      ext z; simp only [mem_inter_iff, mem_Icc, mem_Ioc]; grind
    rw [eq]
    exact measureReal_congr Ioc_ae_eq_Icc

theorem massTo_mono {n} (v : Profile n) (i : Fin n) (rs : List (Row n)) :
    Monotone (massTo v i rs) := by
  letI := v.finite i
  intro a b hab
  exact measureReal_mono (inter_subset_inter_left _ (Icc_subset_Icc_right hab)) 

theorem interval_as_difference {n m} (v : Profile n) (who : Fin m → Fin n)
    (j : Fin m) (rs : List (Row n)) {a b : Point} (h : a ≤ b) :
    value ((restricted v who (region rs)).μ j) a b =
      massTo v (who j) rs b - massTo v (who j) rs a := by
  let u := restricted v who (region rs)
  have diff := PhysicalTarget.profile_interval u j h
  change (u.μ j).real (Icc 0 b.val) - (u.μ j).real (Icc 0 a.val) =
    value (u.μ j) a b at diff
  rw [← diff]
  simp only [u, restricted, measureReal_restrict_apply measurableSet_Icc, massTo, prefixSet]

end AzizMackenzie.ResidueLift

