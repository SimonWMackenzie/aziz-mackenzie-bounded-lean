import ExtractionIndex
import ExtractionSnapshots
import GoLeftStock
import GoLeftFreeTable
namespace AzizMackenzie.ExtractionMarks
open GoLeftPhysical GoLeftControl Target Physical PhysicalTarget SuffixCut IntervalLists Set
variable {n N : ℕ}

def selected (pool : Finset (Fin N)) (j : ℕ) : Prop := j ∈ pool.image Fin.val

theorem selected_iff (pool : Finset (Fin N)) (j : Fin N) : selected pool j.val ↔ j ∈ pool := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    exact (Fin.ext eq : a = j) ▸ ha
  · exact fun h => Finset.mem_image_of_mem _ h

def unusedRows (pool : Finset (Fin N)) (rows : List (AssignedStrips n)) : List (AssignedStrips n) :=
  rows.filter fun r => decide (r.job.snapshot ∉ pool.image Fin.val)

def originalFree (pool : Finset (Fin N)) (rows : List (AssignedStrips n)) (tail : Table n) : Table n :=
  (foundation (unusedRows pool rows) tail).flatten

theorem prefix_family (xs : List (Bundle n)) (z : ℝ) :
    z ∈ stripPrefix (atIndex xs) xs.length ↔ ∃ t ∈ xs, z ∈ area t.table := by
  rw [mem_prefix]
  constructor
  · rintro ⟨b,hb,hz⟩
    exact ⟨xs[b],List.getElem_mem hb,by simpa [atIndex,List.getElem?_eq_getElem hb] using hz⟩
  · rintro ⟨t,ht,hz⟩
    obtain ⟨b,hb,eq⟩ := List.mem_iff_getElem.mp ht
    exact ⟨b,hb,by simpa [atIndex,List.getElem?_eq_getElem hb,eq] using hz⟩

theorem free_support (pool : Finset (Fin N)) (rows : List (AssignedStrips n)) (tail : Table n) (z : ℝ) :
    z ∈ area (originalFree pool rows tail) ↔ z ∈ area tail ∨
    ∃ r ∈ rows, ¬selected pool r.job.snapshot ∧ ∃ t ∈ r.bundles, z ∈ area t.table := by
  unfold originalFree
  rw [flat_area]
  simp only [foundation,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_map,
    unusedRows,List.mem_filter,decide_eq_true_eq,selected]
  aesop

theorem split_extractions {base : Bases N n} {rows : List (AssignedStrips n)}
    (complete : rows.map AssignedStrips.job = familyJobs base) (pool : Finset (Fin N)) {U : Set ℝ} {tail}
    (cust : Custody U (booked rows ++ [area tail])) (z : ℝ) :
    z ∈ U ↔ z ∈ area (originalFree pool rows tail) ∨
      ∃ j ∈ pool, ∃ k : Fin n, z ∈ stripPrefix (atIndex (recorded j.val k rows)) (recorded j.val k rows).length := by
  rw [cust.covers,free_support]
  constructor
  · rintro ⟨a,ha,hz⟩
    rcases List.mem_append.mp ha with old|last
    · obtain ⟨r,hr,inRow⟩ := List.mem_flatMap.mp old
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp inRow
      obtain ⟨j,k,eq⟩ := all_families complete r hr
      by_cases work : j ∈ pool
      · right
        subst r
        exact ⟨j,work,k,(prefix_family ..).mpr ⟨t,ht,hz⟩⟩
      · left; right
        refine ⟨r,hr,?_,t,ht,hz⟩
        rw [eq]
        exact fun yes => work ((selected_iff pool j).mp yes)
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inl (Or.inl hz)
  · rintro ((hz|⟨r,hr,_,t,ht,hz⟩)|⟨j,hj,k,hz⟩)
    · exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),hz⟩
    · exact ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem (f:=fun t => area t.table) ht⟩),hz⟩
    · obtain ⟨t,ht,hz⟩ := (prefix_family ..).mp hz
      exact ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,lookup_family base rows complete j k,
        List.mem_map_of_mem (f:=fun t => area t.table) ht⟩),hz⟩

def selectedRows (rows : List (AssignedStrips n)) (pool : Finset (Fin N))
    (one : ↥pool) (com : Common rows pool) : Selection (↥pool) N n rows :=
  ⟨⟨Subtype.val,Subtype.val_injective⟩,familyOrders rows one.val,
    fun j k => congrFun (com j.val j.property one.val one.property) k⟩

end AzizMackenzie.ExtractionMarks



