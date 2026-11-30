import GoLeftRefund
namespace AzizMackenzie.GoLeftPhysical
open Set MeasureTheory
variable {J : Type*} [DecidableEq J] {n : ℕ} {s : Snapshots J (Fin n) ℝ}
    {μ : Fin n → Measure ℝ} {x : Holdings J (Fin n) ℝ}

structure Inventory (s : Snapshots J (Fin n) ℝ) (whole free : Set ℝ) (x : Holdings J (Fin n) ℝ) : Prop where
  covered : Covered s whole free x
  bank_free : ∀ i, Disjoint (x.bank i) free
  active_free : ∀ j ∈ x.live, Disjoint (rowLand s j) free

namespace PhysicalMove
variable (m : PhysicalMove s μ x)

theorem next_inventory (sep : SeparatedRows s) (outside : BankOutside s x)
    {U free : Set ℝ} (inv : Inventory s U free x)
    (complete : ∀ r, s.rank m.k (m.member r) = r.val) :
    Inventory s U (free ∪ m.refund) m.finish := by
  refine ⟨m.finish_covers inv.covered complete,?_,?_⟩
  · intro i
    apply disjoint_union_right.mpr
    refine ⟨?_,(m.refund_outside_finish sep outside i).symm⟩
    apply disjoint_left.mpr
    intro z bank undistributed
    rcases bank with (old|held)|paid
    · exact (inv.bank_free i).notMem_of_mem_left old undistributed
    · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp held
      exact (inv.active_free j (m.removed_live hj)).notMem_of_mem_left (m.award_inside j i hz) undistributed
    · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp (m.pay_inside i paid)
      exact (inv.active_free j (m.removed_live hj)).notMem_of_mem_left hz undistributed
  · intro j hj
    exact disjoint_union_right.mpr ⟨inv.active_free j (m.survivor_live j hj),(m.refund_outside_live sep j hj).symm⟩

end PhysicalMove
end AzizMackenzie.GoLeftPhysical

