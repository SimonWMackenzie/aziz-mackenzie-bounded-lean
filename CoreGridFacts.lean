import CoreGridGeometry

namespace AzizMackenzie.CoreGridGeometry
open Target Physical PhysicalTarget IntervalLists SuffixCut ExtractionMarks Set
variable {n : ℕ}

structure Grid (v : Profile n) (cutter : Fin n) (input : Table n) (t : Fin n → Table n) : Prop where
  valid : ∀ k, TableValid (profileVal v) (t k)
  ordered : ∀ k, Ordered ((t k).map Cell.ends)
  cover : area input = ⋃ k, area (t k)
  separate : ∀ x y, x ≠ y → Disjoint (area (t x)) (area (t y))
  before : ∀ x y, x < y → Precedes (t x) (t y)
  equal : ∀ k, amount cutter (t k) = amount cutter input / n

def labels (ls : List (Table n)) (k : Fin n) : Table n := ls[k.val]?.getD []

theorem of_chain (v : Profile n) (cutter : Fin n) {input : Table n} {pieces : List (Table n)}
    (count : pieces.length = n)
    (chain : ResidueGrid.Chain (profileVal v) cutter (amount cutter input/n) input pieces)
    (ord : Ordered (input.map Cell.ends)) : Grid v cutter input (labels pieces) := by
  have idx (k : Fin n) : k.val < pieces.length := by rw [count]; exact k.isLt
  have atK (k : Fin n) : labels pieces k = pieces[k.val]'(idx k) := by
    simp [labels,List.getElem?_eq_getElem (idx k)]
  have member (k : Fin n) : labels pieces k ∈ pieces := atK k ▸ List.getElem_mem (idx k)
  have existsK (p : Table n) (h : p ∈ pieces) : ∃ k : Fin n, labels pieces k = p := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    let k : Fin n := ⟨i,count ▸ hi⟩
    exact ⟨k,(atK k).trans e⟩
  have good := chain.valid_ordered ord
  have d := grid_disjoint chain ord
  have o := grid_order chain ord
  refine ⟨fun k => (good _ (member k)).1,fun k => (good _ (member k)).2,?_,?_,?_,?_⟩
  · rw [grid_area chain]
    ext a
    constructor
    · intro ha
      obtain ⟨x,hx,h⟩ := area_member.mp ha
      obtain ⟨k,e⟩ := existsK x hx
      exact mem_iUnion.mpr ⟨k,e ▸ h⟩
    · intro ha
      obtain ⟨k,hk⟩ := mem_iUnion.mp ha
      exact area_member.mpr ⟨_,member k,hk⟩
  · intro x y ne
    rw [atK x,atK y]
    rcases lt_or_gt_of_ne ne with h | h
    · exact List.pairwise_iff_getElem.mp d _ _ (idx x) (idx y) h
    · exact (List.pairwise_iff_getElem.mp d _ _ (idx y) (idx x) h).symm
  · intro x y h
    rw [atK x,atK y]
    exact List.pairwise_iff_getElem.mp o _ _ (idx x) (idx y) h
  · intro k
    obtain ⟨valid,order⟩ := good _ (member k)
    exact (cached_union_value v cutter _ valid order).trans ((chain.physical v cutter ord).2.2 _ (member k))

end AzizMackenzie.CoreGridGeometry
