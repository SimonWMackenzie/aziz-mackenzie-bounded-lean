import GoLeftLaunch
import GoLeftFreeState
import GoLeftSolvent
namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists GoLeftPhysical Set
variable {n N : ℕ} {rows : List (AssignedStrips n)} {U : Set ℝ} {tail : Table n}

theorem return_inside (pool : Finset (Fin N)) (cust : Custody U (booked rows ++ [area tail])) :
    area (originalFree pool rows tail) ⊆ U := by
  intro z hz
  rcases (free_support ..).mp hz with h|⟨r,hr,_,b,hb,hz⟩
  · exact (cust.covers z).mpr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),h⟩
  · exact (cust.covers z).mpr ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r,hr,List.mem_map_of_mem (f:=fun t => area t.table) hb⟩),hz⟩

theorem tail_apart (cust : Custody U (booked rows ++ [area tail]))
    (r : AssignedStrips n) (hr : r ∈ rows) (b : Bundle n) (hb : b ∈ r.bundles) :
    Disjoint (area b.table) (area tail) := by
  exact (List.pairwise_append.mp cust.separate).2.2 _ (List.mem_flatMap.mpr
    ⟨r,hr,List.mem_map_of_mem (f:=fun t => area t.table) hb⟩) _ (List.mem_singleton_self _)

theorem return_vs_work {base : Bases N n} (complete : rows.map AssignedStrips.job = familyJobs base)
    (pool : Finset (Fin N)) (cust : Custody U (booked rows ++ [area tail]))
    (j : Fin N) (working : j ∈ pool) (k : Fin n) (g : ℕ) :
    Disjoint (atIndex (recorded j.val k rows) g) (area (originalFree pool rows tail)) := by
  let r : AssignedStrips n := ⟨familyJob base j k,recorded j.val k rows⟩
  have hr : r ∈ rows := lookup_family base rows complete j k
  apply disjoint_left.mpr
  intro z active retired
  rcases (free_support ..).mp retired with last|⟨a,ha,off,b,member,hz⟩
  · have part := at_part (r:=r) active
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp part
    exact (tail_apart cust r hr b hb).notMem_of_mem_left (eq.symm ▸ active) last
  · have neq : r ≠ a := by
      intro eq
      apply off
      rw [←eq]
      exact (selected_iff pool j).mpr working
    obtain ⟨idx,inBounds,lookup⟩ := List.mem_iff_getElem.mp member
    have back : z ∈ atIndex a.bundles idx := by simpa [atIndex,List.getElem?_eq_getElem inBounds,lookup] using hz
    exact (cust.families_separate hr ha neq g idx).notMem_of_mem_left active back

def activeBases (base : Bases N n) (work : Finset (Fin N)) := pool work (fun j => ⋃ k, area (base j k))

theorem opening_inventory (p : Profile n) (base : Bases N n) (bf : BaseFacts p base U)
    (done : rows.map AssignedStrips.job = familyJobs base) {f : ℝ} {u : Fin n → ℝ}
    (fact : ∀ r ∈ rows, RowFacts p f u r) (cust : Custody U (booked rows ++ [area tail]))
    (work : Finset (Fin N)) (one : ↥work) (same : Common rows work) :
    let sel := selectedRows rows work one same
    let snap := sel.snap base bf done fact cust one
    let lo := originalFree work rows tail
    Inventory snap (U ∪ activeBases base work) (area lo)
      ((opening (Finset.univ : Finset ↥work) lo).view (fun _ => 0)) := by
  intro sel snap lo
  refine ⟨?_,fun _ => empty_disjoint _,?_⟩
  · intro z
    have extract := split_extractions done work cust z
    have bases : z ∈ activeBases base work ↔ ∃ j ∈ work, ∃ k, z ∈ area (base j k) := by
      simp [activeBases,pool]
    change (z ∈ U ∨ z ∈ activeBases base work) ↔
      z ∈ area lo ∨ (∃ _ : Fin n, z ∈ (∅ : Set ℝ)) ∨ z ∈ pool Finset.univ (rowLand snap)
    simp only [notMem_empty,exists_false, false_or,mem_pool,Finset.mem_univ,true_and]
    rw [extract,bases]
    have row (j : ↥work) (k : Fin n) : z ∈ land snap j k ↔
        z ∈ area (base j.val k) ∨ z ∈ stripPrefix (atIndex (recorded j.val k rows)) (recorded j.val k rows).length := by
      change (_ ∨ z ∈ stripPrefix _ (sel.order k).length) ↔ _
      rw [←sel.same j k]
      simp only [bundleAgents,List.length_map]
      rfl
    simp only [rowLand,mem_iUnion,row]
    constructor
    · rintro ((free | ⟨j,hj,k,strip⟩) | ⟨j,hj,k,baseHit⟩)
      · exact Or.inl free
      · exact Or.inr ⟨⟨j,hj⟩,k,Or.inr strip⟩
      · exact Or.inr ⟨⟨j,hj⟩,k,Or.inl baseHit⟩
    · rintro (free | ⟨j,k,baseHit | strip⟩)
      · exact Or.inl (Or.inl free)
      · exact Or.inr ⟨j.val,j.property,k,baseHit⟩
      · exact Or.inl (Or.inr ⟨j.val,j.property,k,strip⟩)
  · intro j _; apply disjoint_left.mpr
    intro z hz free
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    rcases hk with basePiece|strip
    · exact (bf.residue j.val k).notMem_of_mem_left basePiece (return_inside work cust free)
    · obtain ⟨g,_,member⟩ := (mem_prefix ..).mp strip
      exact (return_vs_work done work cust j.val j.property k g).notMem_of_mem_left member free

end AzizMackenzie.ExtractionMarks

