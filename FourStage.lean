import FourSets
import Main

/-! Composition of physical stages, including a permutation of the
four holdings produced at one stage. The stage certificate records both
literal sets and the exact values cached by the query program. -/
namespace AzizMackenzie.FourStage
open Set MeasureTheory Target Main FourSets
abbrev A := Fin 4
abbrev Table := List (Physical.Cell 4)

def region (x : A → Table) := ⋃ i, points (x i)
def append (a b : A → Table) (i : A) := a i ++ b i
noncomputable def raw (a : A → Table) (i j : A) := Physical.amount i (a j)

structure Stage (P : Profile 4) (old : Table) (allocated : A → Table) (left : Table) : Prop where
  pieces : Division (region allocated) (fun i => points (allocated i))
  apart : Disjoint (region allocated) (points left)
  cover : region allocated ∪ points left = points old
  measured : ∀ i j, raw allocated i j = (P.μ i).real (points (allocated j))
  valid : ∀ j, Physical.TableValid (PhysicalTarget.profileVal P) (allocated j)
  validLeft : Physical.TableValid (PhysicalTarget.profileVal P) left
  ordered : IntervalLists.Ordered (left.map Physical.Cell.ends)

namespace Stage
variable {P : Profile 4} {old mid new : Table} {a b : A → Table}

theorem subset_old (s : Stage P old a mid) : region a ⊆ points old := by
  rw [←s.cover]; exact subset_union_left
theorem left_subset_old (s : Stage P old a mid) : points mid ⊆ points old := by
  rw [←s.cover]; exact subset_union_right

theorem permute (s : Stage P old a mid) (p : Equiv.Perm A) :
    Stage P old (a ∘ p) mid := by
  have regionEq : region (a ∘ p) = region a := by
    ext x
    simp only [region,mem_iUnion,Function.comp_apply]
    exact ⟨fun ⟨i,h⟩ => ⟨p i,h⟩,fun ⟨i,h⟩ => ⟨p.symm i,by simpa using h⟩⟩
  refine ⟨⟨fun j => s.pieces.measurable _,?_,rfl⟩,by simpa only [regionEq] using s.apart,
    by simpa only [regionEq] using s.cover,fun i j => s.measured i _,fun j => s.valid _,s.validLeft,s.ordered⟩
  exact fun i j hij => s.pieces.disjoint _ _ (fun e => hij (p.injective e))

theorem region_append (a b : A → Table) : region (append a b) = region a ∪ region b := by
  ext x
  simp only [region,mem_iUnion,append,pts_append,mem_union]
  constructor
  · rintro ⟨j,h|h⟩
    · exact Or.inl ⟨j,h⟩
    · exact Or.inr ⟨j,h⟩
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨i,Or.inl h⟩
    · exact ⟨i,Or.inr h⟩

theorem compose (s : Stage P old a mid) (t : Stage P mid b new) :
    Stage P old (append a b) new := by
  have disj := s.apart.mono_right t.subset_old
  have div := combine_division s.pieces t.pieces disj
  have eq (i : A) : points (append a b i) = points (a i) ∪ points (b i) := pts_append _ _
  refine ⟨?_,?_,?_,?_,?_,t.validLeft,t.ordered⟩
  · simpa only [region_append,eq,Main.combine] using div
  · rw [region_append]
    exact disjoint_union_left.mpr ⟨s.apart.mono_right t.left_subset_old,t.apart⟩
  · rw [region_append,Set.union_assoc,t.cover,s.cover]
  · intro i j
    letI := P.finite i
    change Physical.amount i (a j ++ b j) = _
    rw [FourSets.append_masses,eq]
    change raw a i j + raw b i j = _
    rw [s.measured i j,t.measured i j]
    exact (measureReal_union (disj.mono (s.pieces.within j) (t.pieces.within j))
      (t.pieces.measurable j)).symm
  · intro j c hc
    rcases List.mem_append.mp hc with ha|hb
    · exact s.valid j c ha
    · exact t.valid j c hb

theorem charge (s : Stage P old a mid) (ord : IntervalLists.Ordered (old.map Physical.Cell.ends))
    (tbl : Physical.TableValid (PhysicalTarget.profileVal P) old) (i j : A) :
    raw a i j + Physical.amount i mid ≤ Physical.amount i old := by
  letI := P.finite i
  rw [s.measured, FourSets.same_mass P i mid s.validLeft s.ordered,FourSets.same_mass P i old tbl ord]
  rw [←measureReal_union (s.apart.mono_left (s.pieces.within j)) (FourSets.measurable mid)]
  apply measureReal_mono _ (measure_ne_top _ _)
  rw [←s.cover]
  exact Set.union_subset_union (s.pieces.within j) (fun _ h => h)

theorem apply_permutation (s : Stage P old a mid) (f : A → A) (bij : Function.Bijective f) :
    Stage P old (a ∘ f) mid := s.permute (Equiv.ofBijective f bij)

end Stage
end AzizMackenzie.FourStage



