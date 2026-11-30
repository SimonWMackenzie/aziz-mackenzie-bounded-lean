import FourPartition
import FourStage
import FourGaps

/-! Repeated invocations by a fixed cutter, feeding each exact residual
table to the next call. All admissible physical Cut answers are covered. -/
namespace AzizMackenzie.FourSequence
open Target FourSnapshot FourRoundQueries FourSelect FourInventory FourStage FourSets
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table

structure Call (P : Profile 4) (role : Equiv.Perm A) (before : Table) (x : Data) : Prop where
  observed : x.Realized P
  names : x.role = role
  physical : Stage P before (physicalAward x) (residue x)
  quarter : FourExternal.values x 3 3 = Physical.amount (role 3) before / 4

theorem call (P : Profile 4) (x : Data) (xs : Table)
    (ord : IntervalLists.Ordered (ends xs)) (len : x.grid.length = 4)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (x.role 3)
      (Physical.amount (x.role 3) xs/4) xs x.grid) (h : x.Realized P) :
    Call P x.role xs x := by
  obtain ⟨houses,apart,cover⟩ := FourPartition.partition P x h xs ord len chain
  have same : region (physicalAward x) = FourPartition.used x := houses.covers
  refine ⟨h,rfl,?_,?_⟩
  · refine ⟨by simpa only [same] using houses,by simpa only [same] using apart,
      by simpa only [same] using cover,?_,award_valid P x h,
      residue_valid P x h,residue_sorted P x h xs ord len chain⟩
    intro i j
    exact same_mass P i _ (award_valid P x h j) (award_sorted P x h j)
  · let a := FourCoordinates.labels x.shape (allocate x 3)
    have wh := FourExternal.whole_label x _ h.pattern (FourExternal.cutter_has_whole P x h)
    have value := FourCoordinates.whole_value x.role x.tie x.markOrder x.grid x.shape x.replies 3
      (allocate x 3) wh
    have bound : a.val < x.grid.length := by rw [len]; exact a.isLt
    have member : block x.grid a ∈ x.grid := by
      simpa [block,bound] using List.getElem_mem (l := x.grid) bound
    obtain ⟨v,o⟩ := h.grid_ok a
    exact value.trans ((PhysicalTarget.cached_union_value P (x.role 3) _ v o).trans
      ((chain.physical P (x.role 3) ord).2.2 _ member))

inductive Cores (P : Profile 4) (role : Equiv.Perm A) : Table → List Data → Table → Prop
  | nil (xs : Table) : Cores P role xs [] xs
  | cons {xs x later final} (first : Call P role xs x)
      (next : Cores P role (residue x) later final) : Cores P role xs (x::later) final

namespace Cores
variable {P : Profile 4} {role : Equiv.Perm A} {xs last : Table} {ls : List Data}

theorem subset (h : Cores P role xs ls last) : points last ⊆ points xs := by
  induction h with
  | nil => exact fun _ hi => hi
  | cons first _ ih => exact ih.trans first.physical.left_subset_old

theorem contains (h : Cores P role xs ls last) (x : Data) (mem : x ∈ ls) :
    x.Realized P ∧ x.role = role ∧ IntervalLists.Ordered (ends (residue x)) ∧
      points last ⊆ points (residue x) := by
  induction h with
  | nil => contradiction
  | @cons _ y tail rest first next ih =>
    rcases List.mem_cons.mp mem with eq|inside
    · subst x; exact ⟨first.observed,first.names,first.physical.ordered,next.subset⟩
    · exact ih inside

theorem final_le (h : Cores P role xs ls last) (x : Data) (mem : x ∈ ls)
    (lv : Physical.TableValid (PhysicalTarget.profileVal P) last)
    (lo : IntervalLists.Ordered (ends last)) :
    Physical.amount (role 3) last ≤ FourGaps.rest x := by
  obtain ⟨realized,names,physical,sub⟩ := h.contains x mem
  rw [FourGaps.rest,names,FourSets.same_mass P _ _ lv lo,
    FourSets.same_mass P _ _ (residue_valid P x realized) physical]
  letI := P.finite (role 3)
  exact MeasureTheory.measureReal_mono sub
end Cores
end AzizMackenzie.FourSequence


