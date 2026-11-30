import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-! Physical divisions of an ordered finite union of closed intervals.
Intervals may meet at endpoints. Their values are endpoint differences,
so shared endpoints and degenerate components have zero value. -/

namespace AzizMackenzie.IntervalLists

abbrev Interval := ℝ × ℝ

def carrier : List Interval → Set ℝ
  | [] => ∅
  | c :: xs => Set.Icc c.1 c.2 ∪ carrier xs

def Ordered (xs : List Interval) : Prop :=
  xs.Pairwise (fun c d => c.2 ≤ d.1)

def integral (F : ℝ → ℝ) : List Interval → ℝ
  | [] => 0
  | c :: xs => (F c.2 - F c.1) + integral F xs

theorem mem_carrier {p : ℝ} {xs : List Interval} :
    p ∈ carrier xs ↔ ∃ c ∈ xs, p ∈ Set.Icc c.1 c.2 := by
  induction xs with
  | nil => simp [carrier]
  | cons c xs ih => simp [carrier, ih]

/-- A prefix of the residue can end on a component boundary or within
one component. The remaining components stay in their original order. -/
inductive Partition : List Interval → List Interval → List Interval → Prop
  | start (xs : List Interval) : Partition xs [] xs
  | pass (c : Interval) {xs left right : List Interval}
      (h : Partition xs left right) : Partition (c :: xs) (c :: left) right
  | inside (a x b : ℝ) (xs : List Interval) (hax : a ≤ x) (hxb : x ≤ b) :
      Partition ((a, b) :: xs) [(a, x)] ((x, b) :: xs)

theorem Partition.carrier_eq {xs left right : List Interval}
    (h : Partition xs left right) :
    carrier xs = carrier left ∪ carrier right := by
  induction h with
  | start xs => simp [carrier]
  | pass c h ih => simp only [carrier, ih, Set.union_assoc]
  | inside a x b xs hax hxb =>
    ext y
    simp only [carrier, Set.union_empty, Set.mem_union, Set.mem_Icc]
    constructor
    · rintro (⟨hay, hyb⟩ | hy)
      · rcases le_total y x with hyx | hxy
        · exact Or.inl ⟨hay, hyx⟩
        · exact Or.inr (Or.inl ⟨hxy, hyb⟩)
      · exact Or.inr (Or.inr hy)
    · rintro (⟨hay, hyx⟩ | ⟨hxy, hyb⟩ | hy)
      · exact Or.inl ⟨hay, hyx.trans hxb⟩
      · exact Or.inl ⟨hax.trans hxy, hyb⟩
      · exact Or.inr hy

theorem Partition.lowerBound {xs left right : List Interval}
    (h : Partition xs left right) (q : ℝ)
    (hb : ∀ c ∈ xs, q ≤ c.1) :
    ∀ c ∈ left ++ right, q ≤ c.1 := by
  induction h with
  | start xs => exact hb
  | @pass c xs left right h ih =>
    intro d hd
    change d ∈ c :: (left ++ right) at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hb _ (by simp)
    · exact ih (fun j hj => hb j (List.mem_cons_of_mem _ hj)) d hd
  | inside a x b xs hax hxb =>
    intro d hd
    change d ∈ (a, x) :: (x, b) :: xs at hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · exact hb (a, b) (by simp)
    · exact (hb (a, b) (by simp)).trans hax
    · exact hb _ (List.mem_cons_of_mem _ hd)

theorem Partition.ordered {xs left right : List Interval}
    (h : Partition xs left right) (ho : Ordered xs) :
    Ordered (left ++ right) := by
  induction h with
  | start xs => exact ho
  | @pass c xs left right h ih =>
    obtain ⟨hc, hxs⟩ := List.pairwise_cons.mp ho
    exact List.pairwise_cons.mpr ⟨h.lowerBound c.2 hc, ih hxs⟩
  | inside a x b xs hax hxb =>
    obtain ⟨hb, hxs⟩ := List.pairwise_cons.mp ho
    apply List.pairwise_cons.mpr
    constructor
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact le_rfl
      · exact hxb.trans (hb d hd)
    · exact List.pairwise_cons.mpr ⟨hb, hxs⟩

/-- Component interiors on opposite sides of a partition stay disjoint.
The inequality permits their common cut endpoint. -/
theorem Partition.separates {xs left right : List Interval}
    (h : Partition xs left right) (ho : Ordered xs) :
    ∀ c ∈ left, ∀ d ∈ right, c.2 ≤ d.1 :=
  (List.pairwise_append.mp (h.ordered ho)).2.2

/-- At most one endpoint belongs to both physical outputs. -/
theorem Partition.overlap_subsingleton {xs left right : List Interval}
    (h : Partition xs left right) (ho : Ordered xs) :
    (carrier left ∩ carrier right).Subsingleton := by
  have left_le_right {x y : ℝ} (hx : x ∈ carrier left) (hy : y ∈ carrier right) :
      x ≤ y := by
    obtain ⟨c, hc, hxc⟩ := mem_carrier.mp hx
    obtain ⟨d, hd, hyd⟩ := mem_carrier.mp hy
    exact hxc.2.trans ((h.separates ho c hc d hd).trans hyd.1)
  intro x hx y hy
  exact le_antisymm (left_le_right hx.1 hy.2) (left_le_right hy.1 hx.2)

/-- Splitting is lossless for every endpoint-difference value, including
values with a flat part across the cut. -/
theorem Partition.integral_eq {xs left right : List Interval}
    (h : Partition xs left right) (F : ℝ → ℝ) :
    integral F xs = integral F left + integral F right := by
  induction h with
  | start xs => simp [integral]
  | pass c h ih => simp only [integral, ih, add_assoc]
  | inside a x b xs hax hxb =>
    simp only [integral, add_zero]
    ring

end AzizMackenzie.IntervalLists
