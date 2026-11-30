import Target
import Main

/-! Restricting a recursive division to its physical residue. A division on the
restricted measures can assign removed cake arbitrarily. Intersecting every
returned cell with the residue gives exactly its physical division. -/
namespace AzizMackenzie.ResidueLift
open Set MeasureTheory Target

noncomputable def restricted {n m : ℕ} (v : Profile n) (agent : Fin m → Fin n)
    (s : Set ℝ) : Profile m where
  μ j := (v.μ (agent j)).restrict s
  finite j := by letI := v.finite (agent j); infer_instance
  atomless j := by letI := v.atomless (agent j); infer_instance

private noncomputable def mixed (a b c d : Point) : Cell :=
  if c < a then .closed a (min b d) else .openLeft c (min b d)

/-- Intersection retains a left endpoint exactly when both inputs contain it. -/
noncomputable def meet : Cell → Cell → Cell
  | .closed a b, .closed c d => .closed (max a c) (min b d)
  | .openLeft a b, .openLeft c d => .openLeft (max a c) (min b d)
  | .closed a b, .openLeft c d => mixed a b c d
  | .openLeft a b, .closed c d => mixed c d a b

private theorem mixed_eq (a b c d : Point) :
    (mixed a b c d).points = Icc a.val b.val ∩ Ioc c.val d.val := by
  ext x
  by_cases h : c < a
  · have hc : c.val < a.val := h
    rw [mixed, if_pos h]
    change (a.val ≤ x ∧ x ≤ min b.val d.val) ↔ _
    simp only [mem_Icc, mem_Ioc, mem_inter_iff, le_min_iff]
    grind
  · have hc : a.val ≤ c.val := le_of_not_gt h
    rw [mixed, if_neg h]
    change (c.val < x ∧ x ≤ min b.val d.val) ↔ _
    simp only [mem_Icc, mem_Ioc, mem_inter_iff, le_min_iff]
    grind

theorem meet_eq (p q : Cell) : (meet p q).points = p.points ∩ q.points := by
  cases p with
  | closed a b =>
    cases q with
    | closed c d =>
      ext x
      change (max a.val c.val ≤ x ∧ x ≤ min b.val d.val) ↔ _
      simp only [Cell.points, mem_Icc, mem_inter_iff, max_le_iff, le_min_iff]
      tauto
    | openLeft c d => exact mixed_eq a b c d
  | openLeft a b =>
    cases q with
    | closed c d => exact (mixed_eq c d a b).trans (inter_comm _ _)
    | openLeft c d =>
      ext x
      change (max a.val c.val < x ∧ x ≤ min b.val d.val) ↔ _
      simp only [Cell.points, mem_Ioc, mem_inter_iff, max_lt_iff, le_min_iff]
      tauto

noncomputable def intersect (xs ys : List Cell) : List Cell := xs.flatMap fun x => ys.map (meet x)

private theorem piece_append (xs ys : List Cell) : piece (xs ++ ys) = piece xs ∪ piece ys := by
  induction xs with
  | nil => simp [piece]
  | cons x xs ih => simp [piece, ih, union_assoc]

private theorem piece_map (x : Cell) (ys : List Cell) :
    piece (ys.map (meet x)) = x.points ∩ piece ys := by
  induction ys with
  | nil => simp [piece]
  | cons y ys ih => simp [piece, meet_eq, ih, inter_union_distrib_left]

theorem intersect_eq (xs ys : List Cell) :
    piece (intersect xs ys) = piece xs ∩ piece ys := by
  induction xs with
  | nil => simp [intersect, piece]
  | cons x xs ih =>
    change piece ((ys.map (meet x)) ++ intersect xs ys) = (x.points ∪ piece xs) ∩ piece ys
    rw [piece_append, piece_map, ih, union_inter_distrib_right]

theorem measurable_piece (xs : List Cell) : MeasurableSet (piece xs) := by
  induction xs with
  | nil => exact MeasurableSet.empty
  | cons x xs ih =>
    apply MeasurableSet.union _ ih
    cases x with
    | closed => exact measurableSet_Icc
    | openLeft => exact measurableSet_Ioc

theorem piece_subset_cake (xs : List Cell) : piece xs ⊆ cake := by
  induction xs with
  | nil => exact empty_subset _
  | cons c cs ih =>
    apply union_subset _ ih
    intro x hx
    cases c with
    | closed a b => exact ⟨a.property.1.trans hx.1, hx.2.trans b.property.2⟩
    | openLeft a b => exact ⟨a.property.1.trans hx.1.le, hx.2.trans b.property.2⟩

/-- The recursive allocation is disjoint, exhaustive on the given cells, and
envy-free for the physical valuations of the specified agents. -/
theorem project_allocation {n m : ℕ} (v : Profile n) (agent : Fin m → Fin n)
    (residue : List Cell) (allocation : Allocation m)
    (h : IsAllocation (restricted v agent (piece residue)).μ allocation) :
    let result := fun i => piece (intersect (allocation i) residue)
    Main.Division (piece residue) result ∧ Main.EnvyFree (fun i => v.μ (agent i)) result := by
  dsimp only
  obtain ⟨cover, sep, ef⟩ := h
  refine ⟨⟨fun i => measurable_piece _, ?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [intersect_eq, intersect_eq]
    exact (sep i j hij).mono inter_subset_left inter_subset_left
  · simp only [intersect_eq, ← iUnion_inter, cover, inter_eq_right.mpr (piece_subset_cake residue)]
  · intro i j
    dsimp only
    rw [intersect_eq, intersect_eq]
    have e := ef i j
    change ((v.μ (agent i)).restrict (piece residue)).real (piece (allocation j)) ≤
      ((v.μ (agent i)).restrict (piece residue)).real (piece (allocation i)) at e
    simpa only [measureReal_restrict_apply (measurable_piece _)] using e

end AzizMackenzie.ResidueLift

