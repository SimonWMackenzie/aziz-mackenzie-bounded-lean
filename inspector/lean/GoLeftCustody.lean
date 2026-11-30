import GoLeftLand

namespace AzizMackenzie.GoLeftPhysical
open Set MeasureTheory
variable {J A X : Type*} [DecidableEq J] [DecidableEq A] [Fintype A] [MeasurableSpace X]
variable {s : Snapshots J A X} {μ : A → Measure X} {x : Holdings J A X}
variable (m : PhysicalMove s μ x)

namespace PhysicalMove

def removedRows := m.plan.firstSet ∪ m.plan.secondSet

theorem removed_live : m.removedRows ⊆ x.live := by
  intro j mem
  rcases Finset.mem_union.mp mem with a|b
  · exact (Finset.mem_sdiff.mp a).1
  · exact m.plan.stageOne.retained (Finset.mem_sdiff.mp b).1

theorem survivor_live (j : J) (mem : j ∈ m.plan.stageTwo.keep) : j ∈ x.live :=
  m.plan.stageOne.retained (m.plan.stageTwo.retained mem)

theorem survivor_outside (j : J) (mem : j ∈ m.plan.stageTwo.keep) : j ∉ m.removedRows := by
  intro bad
  rcases Finset.mem_union.mp bad with pre|post
  · exact (Finset.mem_sdiff.mp pre).2 (m.plan.stageTwo.retained mem)
  · exact (Finset.mem_sdiff.mp post).2 mem

theorem finish_outside (separate : SeparatedRows s) (bank : BankOutside s x) :
    BankOutside s m.finish := by
  intro i j hj
  apply afterDeposit_disjoint_survivor x.live m.removedRows m.plan.secondSet
    m.removed_live Finset.subset_union_right (x.bank i) (rowLand s)
    (award s m.holderLabel i) (fun j => s.strip j m.k (x.depth m.k))
    _ (fun a ha => bank i a ha) _ _ m.division (s.rank m.k i) j
    (m.survivor_live j hj) (m.survivor_outside j hj)
  · exact fun _ _ _ _ dif => row_separation s separate _ _ dif
  · exact fun j _ => (released_within s j _ ((m.released i).trans (m.depth_bound _))).trans (land_in_row s j _)
  · exact fun j _ => (strip_within s j m.k m.available).trans (land_in_row s j m.k)

theorem payouts_separate (i a : A) (ne : i ≠ a) :
    Disjoint (paidSet m.share (s.rank m.k i)) (paidSet m.share (s.rank m.k a)) := by
  by_cases hi : s.rank m.k i < x.depth m.k+1
  · by_cases ha : s.rank m.k a < x.depth m.k+1
    · rw [paidSet,dif_pos hi,paidSet,dif_pos ha]
      apply m.division.disjoint
      intro eq
      exact ne ((m.member_rank i hi).symm.trans ((congrArg m.member eq).trans (m.member_rank a ha)))
    · simp [paidSet,hi,ha]
  · simp [paidSet,hi]

theorem awards_separate (sep : SeparatedRows s)
    (i a : A) (ne : i ≠ a) (j t : J) :
    Disjoint (award s m.holderLabel i j) (award s m.holderLabel a t) :=
  (sep j (m.holderLabel i) t (m.holderLabel a) (fun h => ne
    (m.holderLabel.injective (congrArg Prod.snd h)))).mono
    (released_within s j _ ((m.released i).trans (m.depth_bound _)))
    (released_within s t _ ((m.released a).trans (m.depth_bound _)))

/-- Exactly the offered prefix through the current holder's own rank is frozen.
Only a second-phase row diverts its new strip to the payment pool. -/
def setAside (j : J) (k : A) : Set X :=
  if j ∈ m.plan.secondSet ∧ k = m.k then s.strip j m.k (x.depth m.k) else ∅

def givenBack (j : J) (k : A) : Set X :=
  s.returned j k (s.rank k (m.holderLabel.symm k)) \ m.setAside j k

theorem family_account (j : J) (k : A) :
    let i := m.holderLabel.symm k
    let held := s.held j k (s.rank k i)
    Disjoint held (m.givenBack j k) ∧ Disjoint held (m.setAside j k) ∧
      Disjoint (m.givenBack j k) (m.setAside j k) ∧
      held ∪ m.givenBack j k ∪ m.setAside j k = land s j k := by
  classical
  let i := m.holderLabel.symm k
  have cut : s.rank k i ≤ x.depth k := by simpa [i] using m.released i
  have base := s.freeze_partition j k (s.rank k i) (cut.trans (m.depth_bound k))
  have paid : m.setAside j k ⊆ s.returned j k (s.rank k i) := by
    by_cases use : j ∈ m.plan.secondSet ∧ k = m.k
    · have eq := use.2
      rw [setAside,if_pos use,←eq]
      intro z hz
      have available : x.depth k < (s.extractors k).length := by simpa [eq] using m.available
      exact ⟨(mem_prefix ..).mpr ⟨x.depth k,available,hz⟩,
        fun hp => (prefix_disjoint_next (s.strips_disjoint j k) (x.depth k)).notMem_of_mem_left
          (prefix_mono _ cut hp) hz⟩
    · simp [setAside,use]
  refine ⟨base.1.mono_right Set.diff_subset,base.1.mono_right paid,disjoint_sdiff_left,?_⟩
  change (s.held j k (s.rank k i) ∪ (s.returned j k (s.rank k i) \ m.setAside j k)) ∪
    m.setAside j k = _
  rw [Set.union_assoc,Set.diff_union_of_subset paid]
  exact base.2

end PhysicalMove
end AzizMackenzie.GoLeftPhysical


