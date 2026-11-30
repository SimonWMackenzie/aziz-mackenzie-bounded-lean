import FourStage
import ResidueGrid

/-! Reading the physical cells in any of the final one-, two- or
four-piece partitions. Unused agent labels receive the empty table. -/
namespace AzizMackenzie.FourTerminalGrid
open Set MeasureTheory Target Main FourStage FourSets
abbrev A := Fin 4
abbrev Table := List (Physical.Cell 4)

def read (ls : List Table) (i : A) : Table := ls[i.val]?.getD []
def give (ls : List Table) (f : Equiv.Perm A) : A → Table := read ls ∘ f

theorem have_mem (ls : List Table) (i : A) (h : i.val < ls.length) : read ls i ∈ ls := by
  simpa [read,h] using List.getElem_mem (l:=ls) h

theorem read_valid (P : Profile 4) (xs : Table) (ls : List Table) (i : A) (t : ℝ)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) i t xs ls)
    (srt : IntervalLists.Ordered (xs.map Physical.Cell.ends)) (j : A) :
    Physical.TableValid (PhysicalTarget.profileVal P) (read ls j) ∧
      IntervalLists.Ordered ((read ls j).map Physical.Cell.ends) := by
  by_cases h : j.val < ls.length
  · exact chain.valid_ordered srt _ (have_mem ls j h)
  · simp [read,h,Physical.TableValid,IntervalLists.Ordered]

theorem every (P : Profile 4) (xs : Table) (ls : List Table) (i : A) (t : ℝ)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) i t xs ls)
    (srt : IntervalLists.Ordered (xs.map Physical.Cell.ends)) (j : A) (h : j.val < ls.length) :
    Physical.amount i (read ls j) = t := by
  obtain ⟨v,o⟩ := read_valid P xs ls i t chain srt j
  exact (PhysicalTarget.cached_union_value P i _ v o).trans ((chain.physical P i srt).2.2 _ (have_mem ls j h))

theorem award (P : Profile 4) (xs : Table) (ls : List Table) (i : A) (t : ℝ)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) i t xs ls)
    (srt : IntervalLists.Ordered (xs.map Physical.Cell.ends)) (small : ls.length ≤ 4) (f : Equiv.Perm A) :
    Stage P xs (give ls f) [] := by
  obtain ⟨cover,pairwise⟩ := grid_disjoint chain srt
  have regionEq : region (read ls) = points xs := by
    rw [←cover]
    ext x
    simp only [region,mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      by_cases h : j.val < ls.length
      · exact within_list (have_mem ls j h) hj
      · simp [read,h,points,FourSets.unionCells] at hj
    · intro hx
      have index : ∀ (l : List Table), x ∈ allPoints l → ∃ j : ℕ, ∃ hj : j<l.length, x ∈ points (l[j]) := by
        intro l
        induction l with
        | nil => intro h; exact False.elim h
        | cons a l ih =>
          rintro (inA|inL)
          · exact ⟨0,by simp,inA⟩
          · obtain ⟨j,hj,h⟩ := ih inL
            exact ⟨j+1,by simpa using hj,by simpa using h⟩
      obtain ⟨j,hj,h⟩ := index _ hx
      exact ⟨⟨j,hj.trans_le small⟩,by simpa [read,hj] using h⟩
  have before (j k : A) (less : j < k) : Disjoint (points (read ls j)) (points (read ls k)) := by
    by_cases h : k.val < ls.length
    · have hj : j.val < ls.length := Nat.lt_trans less h
      simpa [read,h,hj] using List.pairwise_iff_getElem.mp pairwise j.val k.val hj h less
    · simp [read,h,points,FourSets.unionCells]
  have base : Stage P xs (read ls) [] := by
    refine ⟨⟨fun _ => FourSets.measurable _,?_,rfl⟩,?_,?_,?_,?_,?_,?_⟩
    · intro j k ne
      rcases lt_or_gt_of_ne ne with h|h
      · exact before j k h
      · exact (before k j h).symm
    · simp [points,FourSets.unionCells]
    · simpa [points,FourSets.unionCells] using regionEq
    · intro a b
      have h := read_valid P xs ls i t chain srt b
      exact FourSets.same_mass P a _ h.1 h.2
    · exact fun j => (read_valid P xs ls i t chain srt j).1
    · simp [Physical.TableValid]
    · simp [IntervalLists.Ordered]
  exact base.permute f
end AzizMackenzie.FourTerminalGrid

