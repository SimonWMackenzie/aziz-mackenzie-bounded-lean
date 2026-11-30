import GoLeftCustody
namespace AzizMackenzie.GoLeftPhysical
open Set MeasureTheory
variable {A J X : Type*} [DecidableEq A] [Fintype A] [DecidableEq J] [MeasurableSpace X]
variable {s : Snapshots J A X} {μ : A → Measure X} {x : Holdings J A X}
namespace PhysicalMove
variable (m : PhysicalMove s μ x)

theorem award_inside (j : J) (i : A) : award s m.holderLabel i j ⊆ rowLand s j :=
  (released_within s j _ ((m.released i).trans (m.depth_bound _))).trans (land_in_row s j _)

theorem pay_inside (i : A) : paidSet m.share (s.rank m.k i) ⊆ pool m.removedRows (rowLand s) := by
  intro z hz
  obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp (paidSet_within m.division _ hz)
  exact (mem_pool ..).mpr ⟨j,Finset.mem_union_right _ hj,
    land_in_row s j _ (strip_within s j m.k m.available hz)⟩

theorem award_pay (rows : SeparatedRows s) (i a : A) (j : J) :
    Disjoint (award s m.holderLabel i j) (paidSet m.share (s.rank m.k a)) := by
  apply disjoint_left.mpr
  intro z hz pay
  obtain ⟨l,_,new⟩ := (mem_pool ..).mp (paidSet_within m.division _ pay)
  by_cases eq : l = j
  · subst l
    exact (award_strip_separate s rows j m.k x.depth m.depth_bound m.holderLabel m.released i m.available).notMem_of_mem_left hz new
  · exact (row_separation s rows j l (Ne.symm eq)).notMem_of_mem_left (m.award_inside j i hz)
      (land_in_row s l m.k (strip_within s l m.k m.available new))

theorem finish_apart (rows : SeparatedRows s) (outside : BankOutside s x)
    (apart : Pairwise (fun i a => Disjoint (x.bank i) (x.bank a))) :
    Pairwise (fun i a => Disjoint (m.finish.bank i) (m.finish.bank a)) := by
  intro i a ne
  have old_row (k : A) {j : J} (hj : j ∈ m.removedRows) := outside k j (m.removed_live hj)
  have old_pay (k l : A) : Disjoint (x.bank k) (paidSet m.share (s.rank m.k l)) := by
    apply disjoint_left.mpr
    intro z hz fee
    obtain ⟨j,hj,inside⟩ := (mem_pool ..).mp (m.pay_inside l fee)
    exact (old_row k hj).notMem_of_mem_left hz inside
  apply disjoint_left.mpr
  intro z ai aa
  rcases ai with (old|frozen)|fee
  · rcases aa with (past|settled)|pay
    · exact (apart ne).notMem_of_mem_left old past
    · obtain ⟨j,hj,h⟩ := (mem_pool ..).mp settled
      exact (old_row i hj).notMem_of_mem_left old (m.award_inside j a h)
    · exact (old_pay i a).notMem_of_mem_left old pay
  · obtain ⟨j,hj,h⟩ := (mem_pool ..).mp frozen
    rcases aa with (past|settled)|pay
    · exact (old_row a hj).notMem_of_mem_left past (m.award_inside j i h)
    · obtain ⟨l,_,v⟩ := (mem_pool ..).mp settled
      exact (m.awards_separate rows i a ne j l).notMem_of_mem_left h v
    · exact (m.award_pay rows i a j).notMem_of_mem_left h pay
  · rcases aa with (past|settled)|pay
    · exact (old_pay a i).notMem_of_mem_left past fee
    · obtain ⟨j,_,h⟩ := (mem_pool ..).mp settled
      exact (m.award_pay rows a i j).notMem_of_mem_left h fee
    · exact (m.payouts_separate i a ne).notMem_of_mem_left fee pay

end PhysicalMove
end AzizMackenzie.GoLeftPhysical


