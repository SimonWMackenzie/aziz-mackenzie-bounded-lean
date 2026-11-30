import Target

/-! # Physical intervals and bounded Cut queries

A block records ownership of its left endpoint. Its right endpoint is included.
A bounded Cut can be implemented even when a legal plateau reply lies beyond
the block's right boundary. Clipping that reply preserves the queried value. -/

namespace AzizMackenzie.Selfridge
open Set MeasureTheory Target

structure Block where
  a : Point
  b : Point
  incl : Bool

namespace Block

def Legal (p : Block) : Prop := p.a ≤ p.b

def cell (p : Block) : Cell := if p.incl then .closed p.a p.b else .openLeft p.a p.b

def pts (p : Block) : Set ℝ := p.cell.points
def mass (p : Block) (μ : Measure ℝ) : ℝ := μ.real p.pts
def left (p : Block) (x : Point) : Block := ⟨p.a, x, p.incl⟩
def right (p : Block) (x : Point) : Block := ⟨x, p.b, false⟩

theorem pts_eq (p : Block) :
    p.pts = if p.incl then Icc p.a.val p.b.val else Ioc p.a.val p.b.val := by
  cases p with
  | mk a b incl => cases incl <;> rfl

theorem measurable_pts (p : Block) : MeasurableSet p.pts := by
  rw [pts_eq]
  split <;> first | exact measurableSet_Icc | exact measurableSet_Ioc

theorem mass_eq_value (p : Block) (μ : Measure ℝ) [NoAtoms μ] :
    p.mass μ = value μ p.a p.b := by
  unfold mass value
  rw [pts_eq]
  split
  · rfl
  · exact measureReal_congr Ioc_ae_eq_Icc

theorem split_sets (p : Block) (x : Point) (ha : p.a ≤ x) (hb : x ≤ p.b) :
    (p.left x).pts ∪ (p.right x).pts = p.pts ∧
    Disjoint (p.left x).pts (p.right x).pts := by
  have hax : p.a.val ≤ x.val := ha
  have hxb : x.val ≤ p.b.val := hb
  simp only [pts_eq, left, right, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨Icc_union_Ioc_eq_Icc hax hxb,
      Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1⟩
  · exact ⟨Ioc_union_Ioc_eq_Ioc hax hxb,
      Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂.1⟩

theorem sum_mass (p : Block) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x : Point) (ha : p.a ≤ x) (hb : x ≤ p.b) :
    (p.left x).mass μ + (p.right x).mass μ = p.mass μ := by
  obtain ⟨hu, hd⟩ := p.split_sets x ha hb
  unfold mass
  rw [← measureReal_union hd (p.right x).measurable_pts, hu]

def whole : Block := ⟨start, finish, true⟩

theorem whole_pts : whole.pts = cake := rfl

theorem whole_legal : whole.Legal := by
  change (0:ℝ) ≤ 1
  norm_num

end Block

noncomputable def boundedCut {n k : ℕ} (i : Fin n) (p : Block) (t : ℝ)
    (next : Point → Program n k) : Program n (k+1) :=
  .cut i p.a t fun x => next (min x p.b)

theorem boundedCut_ok {n k : ℕ} (v : Profile n) (i : Fin n) (p : Block) (t : ℝ)
    (next : Point → Program n k) (hp : p.Legal) (ht : 0 ≤ t)
    (hb : t ≤ p.mass (v.μ i))
    (hnext : ∀ x, p.a ≤ x → x ≤ p.b → (p.left x).mass (v.μ i) = t →
      Verified v (next x)) : Verified v (boundedCut i p t next) := by
  letI := v.finite i
  letI := v.atomless i
  rw [p.mass_eq_value] at hb
  obtain ⟨y, _, hy⟩ := v.divisible i p.a p.b hp t ht hb
  refine ⟨⟨y,hy⟩, ?_⟩
  intro x hx
  apply hnext _ (le_min hx.1 hp) (min_le_right _ _)
  rw [Block.mass_eq_value]
  change value (v.μ i) p.a (min x p.b) = t
  by_cases h : x ≤ p.b
  · simpa [min_eq_left h] using hx.2
  · rw [min_eq_right (le_of_not_ge h)]
    apply le_antisymm _ hb
    rw [← hx.2]
    exact measureReal_mono (Icc_subset_Icc_right (le_of_not_ge h : p.b ≤ x))

end AzizMackenzie.Selfridge
