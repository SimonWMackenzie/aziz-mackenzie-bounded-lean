import MainState
import SubCorePhysical

/-! The scheduler instantiates its one-step query-tree operation with the
concrete measured Core program. The proof of the remaining single-call
specification is provided by CorePhysicalResult. -/
namespace AzizMackenzie.MainSchedule
open Target Physical PhysicalTarget Main ResidueLift ExtractionMarks MeasuredExits Set MeasureTheory

def coreCost (n : ℕ) := SubCoreMachine.passes n (n+1)*SubCoreMachine.quota n + (n-1)*(n+1)
def extractAnswer {n} (r : SubCoreMachine.PhysicalReply n) : Answer n :=
  ⟨r.assigned,r.residue⟩

noncomputable def measured (n : ℕ) : Core n (coreCost n) where
  ask {b} i xs next :=
    embedBudget (by rw [ResidueGrid.height_eq]; unfold coreCost; omega)
      (SubCoreMachine.measuredCore i xs (fun _ => .done (fun _ => [])) (fun r => next (extractAnswer r)))

/-- The geometric data and the two whole cutter shares imply the single
contraction needed in every loop. -/
theorem local_of_partition {n} (v : Profile n) (_hn : 2≤n) (i : Fin n) (xs : Table n)
    (valid : Checked v xs) (a : Answer n) (hs : ∀ j, Checked v (a.assigned j))
    (hr : Checked v a.remainder)
    (cover : area xs = (⋃ j, area (a.assigned j)) ∪ area a.remainder)
    (separate : ∀ j k, j≠k → Disjoint (area (a.assigned j)) (area (a.assigned k)))
    (cashSeparate : ∀ j, Disjoint (area (a.assigned j)) (area a.remainder))
    (envy : ∀ j k, amount j (a.assigned k) ≤ amount j (a.assigned j))
    (full : ∃ j ≠ i, amount i (a.assigned i) = amount i xs / n ∧
      amount i (a.assigned j) = amount i xs / n) : Local v i xs a := by
  letI (j : Fin n) := v.finite j
  have dv : Division (⋃ j, area (a.assigned j)) (fun j => area (a.assigned j)) :=
    ⟨fun j => area_meas _,separate,rfl⟩
  have apart : Disjoint (⋃ j, area (a.assigned j)) (area a.remainder) :=
    Set.disjoint_iUnion_left.mpr cashSeparate
  have rem : area a.remainder ⊆ area xs := cover ▸ subset_union_right
  refine ⟨hs,hr,dv,cover,apart,envy,?_,?_,full⟩
  · intro j
    rw [value_area v j _ hr.valid hr.ordered,value_area v j _ valid.valid valid.ordered]
    exact measureReal_mono rem
  · obtain ⟨j,ne,own,other⟩ := full
    let c := area (a.assigned i)
    let d := area (a.assigned j)
    have subset : (c ∪ d) ∪ area a.remainder ⊆ area xs := by
      rw [cover]
      exact union_subset_union (union_subset (subset_iUnion (fun k => area (a.assigned k)) i) (subset_iUnion (fun k => area (a.assigned k)) j)) subset_rfl
    have mass := measureReal_mono (μ := v.μ i) subset
    rw [measureReal_union (disjoint_union_left.mpr ⟨cashSeparate i,cashSeparate j⟩) (area_meas _),
      measureReal_union (separate _ _ ne.symm) (area_meas _)] at mass
    rw [←value_area v i _ (hs i).valid (hs i).ordered,←value_area v i _ (hs j).valid (hs j).ordered,
      ←value_area v i _ hr.valid hr.ordered,←value_area v i _ valid.valid valid.ordered,own,other] at mass
    linarith [show (1-2/(n:ℝ))*amount i xs = amount i xs - 2*(amount i xs/(n:ℝ)) by ring]

end AzizMackenzie.MainSchedule

