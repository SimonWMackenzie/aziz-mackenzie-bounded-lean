import GoLeftLaunch
namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget IntervalLists SuffixCut GoLeftPhysical Set

variable {n N : ℕ} {rows : List (AssignedStrips n)} {tail : Table n}

theorem anchored_member {xs : List (Table n)} {a : Table n} (h : a ∈ xs) : Anchored xs.flatten a :=
  fun c hc => ⟨c,List.mem_flatten.mpr ⟨a,h,hc⟩,rfl⟩

theorem opening_anchor (work : Finset (Fin N)) :
    Anchored (foundation rows tail).flatten (originalFree work rows tail) := by
  intro c hc
  obtain ⟨a,ha,mem⟩ := List.mem_flatten.mp hc
  apply anchored_member (a:=a) (xs:=foundation rows tail) _ c mem
  rcases List.mem_append.mp ha with b|last
  · obtain ⟨r,hr,b⟩ := List.mem_flatMap.mp b
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp hr).1,b⟩)
  · exact List.mem_append_right _ last

theorem strip_anchor {J : Type*} (sel : Selection J N n rows) (base : Bases N n)
    (complete : rows.map AssignedStrips.job = familyJobs base) (j : J) (k : Fin n) (g : ℕ) :
    Anchored (foundation rows tail).flatten ((sel.tables base).strip j k g) := by
  let r := sel.row base j k
  change Anchored _ (tablesAt r.bundles g)
  by_cases ig : g < r.bundles.length
  · simp only [tablesAt,List.getElem?_eq_getElem ig,Option.map_some,Option.getD_some]
    apply anchored_member
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,sel.row_mem base complete j k,
      List.mem_map_of_mem (f:=Bundle.table) (List.getElem_mem ig)⟩)
  · simp [tablesAt,List.getElem?_eq_none (Nat.le_of_not_gt ig),Anchored]

theorem anchored_subset {orig xs : Table n} (h : Anchored orig xs) : area xs ⊆ area orig := by
  intro z hz
  obtain ⟨c,hc,hit⟩ := (area_mem_iff xs z).mp hz
  obtain ⟨d,hd,eq⟩ := h c hc
  exact (area_mem_iff orig z).mpr ⟨d,hd,by simpa [PoolTables.cellArea,eq] using hit⟩

theorem foundation_area (xs : Table n) (cust : Custody (area xs) (booked rows ++ [area tail])) :
    area (foundation rows tail).flatten = area xs := by
  ext z
  rw [flat_area,cust.covers]
  simp only [foundation,booked,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_singleton]
  aesop

end AzizMackenzie.ExtractionMarks
