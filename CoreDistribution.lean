import CoreGridFacts

namespace AzizMackenzie.CoreGridGeometry
open Target Physical PhysicalTarget IntervalLists SuffixCut ExtractionMarks Set
variable {n : ℕ}

theorem flat_area {α : Type} (ks : List α) (t : α → Table n) :
    area (ks.flatMap t) = ⋃ k ∈ ks, area (t k) := by
  induction ks with
  | nil => simp [area,region]
  | cons k ks ih =>
    have append (a b : Table n) : area (a++b) = area a ∪ area b := by
      induction a with
      | nil => simp [area,region]
      | cons c a h => exact (congrArg (_ ∪ ·) h).trans (union_assoc ..).symm
    simp [List.flatMap_cons,append,ih]

theorem flat_ordered {α : Type} (ks : List α) (t : α → Table n)
    (each : ∀ k ∈ ks, Ordered ((t k).map Cell.ends))
    (before : ks.Pairwise (fun i j => Precedes (t i) (t j))) :
    Ordered ((ks.flatMap t).map Cell.ends) := by
  induction ks with
  | nil => simp [Ordered]
  | cons k ks ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp before
    rw [List.flatMap_cons,List.map_append]
    apply List.pairwise_append.mpr
    refine ⟨each k List.mem_cons_self,ih (fun j hj => each j (List.mem_cons_of_mem k hj)) tail,?_⟩
    intro a ha b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp hc
    exact head j hj a ha c.ends (List.mem_map.mpr ⟨c,hc,rfl⟩)

structure Distribution (v : Profile n) (input : Table n) (shares : Fin n → Table n)
    (ws : Table n) : Prop where
  valid : ∀ i, TableValid (profileVal v) (shares i)
  ordered : ∀ i, Ordered ((shares i).map Cell.ends)
  wasteValid : TableValid (profileVal v) ws
  wasteOrdered : Ordered (ws.map Cell.ends)
  cover : area input = (⋃ i, area (shares i)) ∪ area ws
  separate : ∀ i j, i ≠ j → Disjoint (area (shares i)) (area (shares j))
  wasteSeparate : ∀ i, Disjoint (area (shares i)) (area ws)

theorem Distribution.of_splits {v : Profile n} {cutter input t} (g : Grid v cutter input t)
    (waste shares : Fin n → Table n) (key : Fin n ≃ Fin n)
    (partition : ∀ i, Partition ((t (key i)).map Cell.ends) ((waste (key i)).map Cell.ends)
      ((shares i).map Cell.ends))
    (leftValid : ∀ k, TableValid (profileVal v) (waste k))
    (rightValid : ∀ i, TableValid (profileVal v) (shares i)) :
    Distribution v input shares ((List.finRange n).flatMap waste) := by
  have parts (k : Fin n) := partition (key.symm k)
  simp only [Equiv.apply_symm_apply] at parts
  have pp (i : Fin n) : area (t (key i)) = area (waste (key i)) ∪ area (shares i) :=
    partition_area (partition i)
  have right (i : Fin n) : area (shares i) ⊆ area (t (key i)) := pp i ▸ subset_union_right
  have left (k : Fin n) : area (waste k) ⊆ area (t k) := by
    have eq : area (t k) = area (waste k) ∪ area (shares (key.symm k)) := partition_area (parts k)
    rw [eq]
    exact subset_union_left
  have geom : area ((List.finRange n).flatMap waste) = ⋃ k, area (waste k) := by
    simp [flat_area]
  have sorted : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intros
    simpa using (by assumption : _ < _)
  refine ⟨rightValid,fun i => (List.pairwise_append.mp ((partition i).ordered (g.ordered _))).2.1,?_,?_,?_,?_,?_⟩
  · intro c hc
    obtain ⟨k,hk,hc⟩ := List.mem_flatMap.mp hc
    exact leftValid k c hc
  · apply flat_ordered
    · intro k _
      exact (List.pairwise_append.mp ((parts k).ordered (g.ordered k))).1
    · exact sorted.imp (fun {a b} h => prefix_precedes (g.before a b h) (parts a) (parts b))
  · rw [geom,g.cover]
    ext z
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨i,rfl⟩ := key.surjective k
      rcases (pp i ▸ hk) with h | h
      · exact Or.inr ⟨_,h⟩
      · exact Or.inl ⟨_,h⟩
    · rintro (⟨i,h⟩ | ⟨k,h⟩)
      · exact ⟨_,right i h⟩
      · exact ⟨_,left k h⟩
  · intro i j ne
    exact ((g.separate _ _ (fun eq => ne (key.injective eq))).mono_left (right i)).mono_right (right j)
  · intro i
    rw [geom]
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp hw
    by_cases eq : k = key i
    · subst k
      exact disjoint_left.mp (partition_areas_disjoint (partition i) (g.ordered _)) hk hz
    · exact disjoint_left.mp (g.separate _ _ (Ne.symm eq)) (right i hz) (left k hk)

end AzizMackenzie.CoreGridGeometry

