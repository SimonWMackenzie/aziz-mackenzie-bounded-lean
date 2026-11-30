import GoLeftBank
import GoLeftTransaction
namespace AzizMackenzie.GoLeftPhysical
open Set MeasureTheory GoLeftControl
variable {A J X : Type*} [DecidableEq A] [Fintype A] [DecidableEq J] [MeasurableSpace X]
variable {s : Snapshots J A X} {μ : A → Measure X} {x : Holdings J A X}

def Covered (s : Snapshots J A X) (whole free : Set X) (x : Holdings J A X) : Prop :=
  ∀ z, z ∈ whole ↔ z ∈ free ∨ (∃ i, z ∈ x.bank i) ∨ z ∈ pool x.live (rowLand s)

namespace PhysicalMove
variable (m : PhysicalMove s μ x)

def refund := pool m.removedRows (fun j => ⋃ k, m.givenBack j k)

theorem refund_inside : m.refund ⊆ pool m.removedRows (rowLand s) := by
  intro z mem
  obtain ⟨j,hj,inside⟩ := (mem_pool ..).mp mem
  obtain ⟨k,hk⟩ := mem_iUnion.mp inside
  exact (mem_pool ..).mpr ⟨j,hj,land_in_row s j k (Or.inr hk.1.1)⟩

theorem paid_covers (all : ∀ r, s.rank m.k (m.member r) = r.val) :
    pool m.plan.secondSet (fun j => s.strip j m.k (x.depth m.k)) =
      ⋃ i, paidSet m.share (s.rank m.k i) := by
  ext z
  constructor
  · intro hz
    rw [←m.division.covers] at hz
    obtain ⟨r,hr⟩ := mem_iUnion.mp hz
    apply mem_iUnion.mpr
    exact ⟨m.member r,by simpa only [all,paidSet,dif_pos r.isLt,Fin.eta] using hr⟩
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact paidSet_within m.division _ hi

theorem settle_removed (complete : ∀ r, s.rank m.k (m.member r) = r.val) (z : X) :
    z ∈ pool m.removedRows (rowLand s) ↔ z ∈ m.refund ∨
      (∃ i, z ∈ pool m.removedRows (award s m.holderLabel i)) ∨
      (∃ i, z ∈ paidSet m.share (s.rank m.k i)) := by
  constructor
  · intro inside
    obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp inside
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    rw [←(m.family_account j k).2.2.2] at hk
    rcases hk with (held|refunded)|shared
    · right; left
      refine ⟨m.holderLabel.symm k,(mem_pool ..).mpr ⟨j,hj,?_⟩⟩
      simpa only [award,Equiv.apply_symm_apply] using held
    · exact Or.inl ((mem_pool ..).mpr ⟨j,hj,mem_iUnion.mpr ⟨k,refunded⟩⟩)
    · by_cases use : j ∈ m.plan.secondSet ∧ k=m.k
      · have goal : z ∈ pool m.plan.secondSet (fun j => s.strip j m.k (x.depth m.k)) :=
          (mem_pool ..).mpr ⟨j,use.1,by simpa [setAside,use] using shared⟩
        rw [m.paid_covers complete] at goal
        exact Or.inr (Or.inr (mem_iUnion.mp goal))
      · simp [setAside,use] at shared
  · rintro (refunded|⟨i,held⟩|⟨i,paid⟩)
    · exact m.refund_inside refunded
    · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp held
      exact (mem_pool ..).mpr ⟨j,hj,m.award_inside j i hz⟩
    · exact m.pay_inside i paid

theorem finish_covers {whole free : Set X} (prev : Covered s whole free x)
    (all : ∀ r, s.rank m.k (m.member r) = r.val) :
    Covered s whole (free ∪ m.refund) m.finish := by
  intro z
  have divide : z ∈ pool x.live (rowLand s) ↔
      z ∈ pool m.removedRows (rowLand s) ∨ z ∈ pool m.finish.live (rowLand s) := by
    simp only [mem_pool,finish,removedRows,m.plan.partition,Finset.mem_union]
    aesop
  rw [prev,divide,m.settle_removed all]
  simp only [finish,afterDeposit,mem_union,removedRows]
  aesop

end PhysicalMove

theorem Turn.member_position {n : ℕ} {s : Snapshots J (Fin n) X} {x : Holdings J (Fin n) X}
    (t : Turn s x) (r : Fin (x.depth t.label+1)) : s.rank t.label (t.players r) = r.val := by
  rw [←t.rank_agrees]
  have bound : x.depth t.label ≤ (t.o.names t.label).length := t.bound t.label
  have inside : r.val < (word t.o t.label).length := r.isLt.trans_le (Nat.succ_le_succ bound)
  exact (word_unique t.o t.label).idxOf_getElem r.val inside

end AzizMackenzie.GoLeftPhysical


