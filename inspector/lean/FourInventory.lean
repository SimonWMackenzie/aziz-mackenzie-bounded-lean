import FourSelect
import FourSupport
import FourPieces
import FourSets

/-! Invariants on the physical outputs of an entire four-agent Core.
Whole labels and the actual runner-up suffixes partition the old residue
together with the new ordered list of returned prefixes. -/
namespace AzizMackenzie.FourInventory
open Target FourSnapshot FourRoundQueries FourSelect Set MeasureTheory
abbrev A := Fin 4
abbrev Table := FourMarks.Table
abbrev B := List IntervalLists.Interval

def ends (t : Table) : B := t.map Physical.Cell.ends

noncomputable def original (x : Data) (i : A) := FourCoordinates.labels x.shape
  (allocate x (x.role.symm i))

theorem original_bij (P : Profile 4) (x : Data) (h : x.Realized P) :
    Function.Bijective (original x) := by
  have b := (allocation_ok P x h).1
  have ep : Function.Bijective (allocate x) := ⟨FourSupport.injective_of_assignment b,
    fun j => ⟨(b j).choose,(b j).choose_spec.1⟩⟩
  exact (FourCoordinates.labels x.shape).bijective.comp (ep.comp x.role.symm.bijective)

theorem envy (P : Profile 4) (x : Data) (h : x.Realized P) (i j : A) :
    Physical.amount i (physicalAward x j) ≤ Physical.amount i (physicalAward x i) := by
  have ef := (allocation_ok P x h).2.2.2 (x.role.symm i) (allocate x (x.role.symm j))
  simpa [physicalAward,Data.v,FourCoordinates.valued] using ef

theorem cut_ok (P : Profile 4) (x : Data) (h : x.Realized P) (a : A) :
    ∃ i t, Physical.Certified (PhysicalTarget.profileVal P) i (block x.grid a) t (x.cut a) :=
  FourCrop.physical P x.role x.tie x.markOrder x.grid x.shape h.pattern x.replies h.observed
    (fun j => (h.grid_ok j).1) a

theorem residue_valid (P : Profile 4) (x : Data) (h : x.Realized P) :
    Physical.TableValid (PhysicalTarget.profileVal P) (residue x) := by
  intro cell mem
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,c⟩ := cut_ok P x h a
  exact c.leftValid cell ha

theorem award_valid (P : Profile 4) (x : Data) (h : x.Realized P) (j : A) :
    Physical.TableValid (PhysicalTarget.profileVal P) (physicalAward x j) := by
  obtain ⟨_,_,c⟩ := cut_ok P x h (original x j)
  exact c.rightValid

theorem grid_four (x : Data) (len : x.grid.length = 4) :
    x.grid = [block x.grid 0,block x.grid 1,block x.grid 2,block x.grid 3] := by
  simpa [block,len] using List.eq_getElem_of_length_eq_four x.grid len

theorem residue_sorted (P : Profile 4) (x : Data) (h : x.Realized P) (xs : Table)
    (ord : IntervalLists.Ordered (ends xs)) (len : x.grid.length = 4)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (x.role 3)
      (Physical.amount (x.role 3) xs/4) xs x.grid) :
    IntervalLists.Ordered (ends (residue x)) := by
  let old := fun a : A => ends (block x.grid a)
  let pair := fun a : A => (ends (x.cut a).left,ends (x.cut a).right)
  have part (a : A) : IntervalLists.Partition (old a) (pair a).1 (pair a).2 := by
    obtain ⟨_,_,c⟩ := cut_ok P x h a
    exact c.partition
  have cuts : List.Forall₂ (fun a (b : B × B) => IntervalLists.Partition a b.1 b.2)
      [old 0,old 1,old 2,old 3] [pair 0,pair 1,pair 2,pair 3] :=
    .cons (part 0) (.cons (part 1) (.cons (part 2) (.cons (part 3) .nil)))
  have ordered := FourPieces.ordered_grid chain ord
  rw [grid_four x len] at ordered
  have sorted := FourPieces.residue_ordered cuts ordered
  simpa [FourPieces.retained,ends,residue,pair,List.finRange_succ] using sorted

theorem award_sorted (P : Profile 4) (x : Data) (h : x.Realized P) (j : A) :
    IntervalLists.Ordered (ends (physicalAward x j)) := by
  obtain ⟨_,_,c⟩ := cut_ok P x h (original x j)
  exact (List.pairwise_append.mp (c.partition.ordered (h.grid_ok _).2)).2.1

theorem fair_sets (P : Profile 4) (x : Data) (h : x.Realized P) (i j : A) :
    (P.μ i).real (FourSets.points (physicalAward x j)) ≤
      (P.μ i).real (FourSets.points (physicalAward x i)) := by
  rw [←FourSets.same_mass P i _ (award_valid P x h j) (award_sorted P x h j),
      ←FourSets.same_mass P i _ (award_valid P x h i) (award_sorted P x h i)]
  exact envy P x h i j

theorem grids (x : Data) (len : x.grid.length = 4) :
    (⋃ a : A, FourSets.points (block x.grid a)) = FourSets.allPoints x.grid := by
  conv_rhs => rw [grid_four x len]
  ext y
  simp only [Set.mem_iUnion,FourSets.allPoints,Set.mem_union,Set.mem_empty_iff_false,or_false]
  constructor
  · rintro ⟨a,h⟩
    fin_cases a <;> tauto
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩

theorem residue_set (x : Data) :
    FourSets.points (residue x) = ⋃ a : A, FourSets.points (x.cut a).left := by
  have four : List.finRange 4 = [0,1,2,3] := by decide +kernel
  rw [residue,four]
  simp only [List.flatMap_cons,List.flatMap_nil,FourSets.pts_append]
  ext y
  simp only [Set.mem_iUnion,Set.mem_union]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact False.elim h
  · rintro ⟨a,h⟩
    fin_cases a <;> tauto
end AzizMackenzie.FourInventory

