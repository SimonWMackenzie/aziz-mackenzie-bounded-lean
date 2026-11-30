import GoLeftCoverage
import GoLeftFreeze
namespace AzizMackenzie.GoLeftPhysical
open Target Physical PhysicalTarget SuffixCut ExtractionMarks Set MeasureTheory
variable {n : ℕ} {J : Type*} [DecidableEq J] {s : Snapshots J (Fin n) ℝ} {μ : Fin n → Measure ℝ}
variable {x : Holdings J (Fin n) ℝ}
namespace PhysicalMove
variable (m : PhysicalMove s μ x)

theorem refund_no_award (sep : SeparatedRows s) (i : Fin n) (j t : J) (k : Fin n) :
    Disjoint (award s m.holderLabel i j) (m.givenBack t k) := by
  by_cases share : (j,m.holderLabel i) = (t,k)
  · obtain rfl : j = t := congrArg Prod.fst share
    obtain rfl : k = m.holderLabel i := (congrArg Prod.snd share).symm
    simpa [award] using (m.family_account j (m.holderLabel i)).1
  · exact (sep j (m.holderLabel i) t k share).mono
      (released_within s j _ ((m.released i).trans (m.depth_bound _)))
      (fun z hz => Or.inr hz.1.1)

theorem refund_no_fee (sep : SeparatedRows s) (j t : J) (k : Fin n)
    (selected : t ∈ m.plan.secondSet) : Disjoint (m.givenBack j k) (s.strip t m.k (x.depth m.k)) := by
  by_cases same : (j,k) = (t,m.k)
  · obtain rfl : j = t := congrArg Prod.fst same
    have leq := congrArg Prod.snd same
    have paid : m.setAside j k = s.strip j m.k (x.depth m.k) := if_pos ⟨selected,leq⟩
    exact paid ▸ (m.family_account j k).2.2.1
  · exact (sep j k t m.k same).mono (fun z hz => Or.inr hz.1.1) (strip_within s t m.k m.available)

theorem refund_outside_finish (sep : SeparatedRows s) (out : BankOutside s x) (i : Fin n) :
    Disjoint m.refund (m.finish.bank i) := by
  apply disjoint_left.mpr
  intro z refund bank
  obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp refund
  obtain ⟨k,back⟩ := mem_iUnion.mp hz
  rcases bank with (old|award)|pay
  · exact (out i j (m.removed_live hj)).notMem_of_mem_left old
      (land_in_row s j k (Or.inr back.1.1))
  · obtain ⟨t,_,paid⟩ := (mem_pool ..).mp award
    exact (m.refund_no_award sep i t j k).notMem_of_mem_left paid back
  · obtain ⟨t,ht,fee⟩ := (mem_pool ..).mp (paidSet_within m.division _ pay)
    exact (m.refund_no_fee sep j t k ht).notMem_of_mem_left back fee

theorem refund_outside_live (sep : SeparatedRows s) (a : J) (ha : a ∈ m.finish.live) :
    Disjoint m.refund (rowLand s a) := by
  apply disjoint_left.mpr
  intro z refund live
  obtain ⟨j,hj,inRow⟩ := (mem_pool ..).mp (m.refund_inside refund)
  have neq : j ≠ a := fun eq => m.survivor_outside a ha (eq ▸ hj)
  exact (row_separation s sep j a neq).notMem_of_mem_left inRow live

end PhysicalMove
end AzizMackenzie.GoLeftPhysical


