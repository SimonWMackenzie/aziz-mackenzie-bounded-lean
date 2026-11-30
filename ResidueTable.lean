import ResidueProgram

/-! The residue compiler consumes exactly the component table used by the
physical split queries. Endpoint ownership may be chosen independently for
each component. The choice does not change any cached value. -/
namespace AzizMackenzie.ResidueLift
open Target MeasureTheory PhysicalTarget IntervalLists

private noncomputable def point (x : ℝ) : Point :=
  if h : x ∈ Physical.UnitCake then ⟨x,h⟩ else Target.start
private theorem point_eq {x : ℝ} (h : x ∈ Physical.UnitCake) : (point x).val = x := by
  simp [point,h]

noncomputable def fromCell {n : ℕ} (closedLeft : Physical.Cell n → Bool)
    (c : Physical.Cell n) : Row n :=
  ⟨⟨point c.ends.1, point c.ends.2, closedLeft c⟩, c.cached⟩

noncomputable def fromTable {n : ℕ} (closedLeft : Physical.Cell n → Bool)
    (xs : List (Physical.Cell n)) : List (Row n) := xs.map (fromCell closedLeft)

theorem fromTable_sound {n : ℕ} (v : Profile n) (closedLeft : Physical.Cell n → Bool)
    (xs : List (Physical.Cell n)) (good : Physical.TableValid (profileVal v) xs)
    (sorted : Ordered (xs.map Physical.Cell.ends)) : Sound v (fromTable closedLeft xs) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    change (point c.ends.1).val ≤ (point c.ends.2).val
    simpa only [point_eq (good c hc).left,point_eq (good c hc).right] using (good c hc).order
  · intro r hr i
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    letI := v.atomless i
    let h := good c hc
    rw [Selfridge.Block.mass_eq_value]
    change c.cached i = value (v.μ i) (point c.ends.1) (point c.ends.2)
    have ab : point c.ends.1 ≤ point c.ends.2 := by
      change (point c.ends.1).val ≤ (point c.ends.2).val
      rw [point_eq h.left,point_eq h.right]
      exact h.order
    rw [← profile_interval v i ab,point_eq h.left,point_eq h.right]
    exact h.values i
  · apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp sorted).imp_of_mem
    intro c d hc hd le
    change (point c.ends.2).val ≤ (point d.ends.1).val
    simpa only [point_eq (good c hc).right, point_eq (good d hd).left] using le

/-- Half-open table cells give the same physical points used by the
extraction and allocation tables, including at shared boundaries. -/
theorem halfOpen_table {n : ℕ} (v : Profile n) (xs : List (Physical.Cell n))
    (good : Physical.TableValid (profileVal v) xs) (x : ℝ) :
    x ∈ region (fromTable (fun _ => false) xs) ↔
      ∃ c ∈ xs, c.ends.1 < x ∧ x ≤ c.ends.2 := by
  rw [region_iff]
  constructor
  · rintro ⟨r,hr,hm⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    refine ⟨c,hc,?_⟩
    change (point c.ends.1).val < x ∧ x ≤ (point c.ends.2).val at hm
    rwa [point_eq (good c hc).left, point_eq (good c hc).right] at hm
  · rintro ⟨c,hc,hm⟩
    refine ⟨fromCell (fun _ => false) c, List.mem_map_of_mem hc,?_⟩
    change (point c.ends.1).val < x ∧ x ≤ (point c.ends.2).val
    rwa [point_eq (good c hc).left, point_eq (good c hc).right]


end AzizMackenzie.ResidueLift

