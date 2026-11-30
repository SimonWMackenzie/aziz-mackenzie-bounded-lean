import ExtractionFamilies

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists Set GoLeftPhysical
variable {n : ℕ}

def tablesAt (xs : List (Bundle n)) (b : ℕ) : Table n := ((xs[b]?).map Bundle.table).getD []

theorem at_geometry (xs : List (Bundle n)) (b : ℕ) : area (tablesAt xs b) = atIndex xs b := by
  cases h : xs[b]? <;> simp [tablesAt,atIndex,h,area,region]

theorem at_sound {p : Profile n} {r : AssignedStrips n} (h : SoundFamily p r) (b : ℕ) :
    TableValid (profileVal p) (tablesAt r.bundles b) ∧ Ordered ((tablesAt r.bundles b).map Cell.ends) := by
  by_cases i : b < r.bundles.length
  · simpa [tablesAt,List.getElem?_eq_getElem i] using h.measured r.bundles[b] (List.getElem_mem i)
  · simp [tablesAt,List.getElem?_eq_none (Nat.le_of_not_gt i),TableValid,Ordered]

def parts (r : AssignedStrips n) := r.bundles.map (fun b => area b.table)

theorem at_part {r : AssignedStrips n} {b : ℕ} {z : ℝ} (h : z ∈ atIndex r.bundles b) :
    atIndex r.bundles b ∈ parts r := by
  by_cases i : b < r.bundles.length
  · simp only [atIndex,List.getElem?_eq_getElem i,Option.map_some,Option.getD_some]
    exact List.mem_map_of_mem (f:=fun t : Bundle n => area t.table) (List.getElem_mem i)
  · simp [atIndex,List.getElem?_eq_none (Nat.le_of_not_gt i)] at h

theorem Custody.strips_within {U : Set ℝ} {rows : List (AssignedStrips n)} {tail : Table n}
    (h : Custody U (booked rows ++ [area tail])) {r} (hr : r ∈ rows) (b : ℕ) :
    atIndex r.bundles b ⊆ U := by
  intro z hz
  exact (h.covers z).mpr ⟨_,List.mem_append_left _ (List.mem_flatMap.mpr ⟨r,hr,at_part hz⟩),hz⟩

theorem Custody.strips_separate {U : Set ℝ} {rows : List (AssignedStrips n)} {tail : Table n}
    (h : Custody U (booked rows ++ [area tail])) {r} (hr : r ∈ rows) :
    Pairwise (fun a b => Disjoint (atIndex r.bundles a) (atIndex r.bundles b)) := by
  have within := (List.pairwise_flatMap.mp (List.pairwise_append.mp h.separate).1).1 r hr
  have indexed := List.pairwise_iff_getElem.mp (List.pairwise_map.mp within)
  intro a b ne
  by_cases ia : a < r.bundles.length
  · by_cases ib : b < r.bundles.length
    · simp only [atIndex,List.getElem?_eq_getElem ia,List.getElem?_eq_getElem ib,Option.map_some,Option.getD_some]
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact indexed a b ia ib lt
      · exact (indexed b a ib ia gt).symm
    · simp [atIndex,List.getElem?_eq_none (Nat.le_of_not_gt ib)]
  · simp [atIndex,List.getElem?_eq_none (Nat.le_of_not_gt ia)]

theorem Custody.families_separate {U : Set ℝ} {rows : List (AssignedStrips n)} {tail : Table n}
    (h : Custody U (booked rows ++ [area tail])) {r t} (hr : r ∈ rows) (ht : t ∈ rows) (ne : r ≠ t)
    (a b : ℕ) : Disjoint (atIndex r.bundles a) (atIndex t.bundles b) := by
  have between := (List.pairwise_flatMap.mp (List.pairwise_append.mp h.separate).1).2
  have relation := between.forall (by intro a b e A hA B hB; exact (e B hB A hA).symm) hr ht ne
  exact disjoint_left.mpr fun z hz h'z => (relation _ (at_part hz) _ (at_part h'z)).notMem_of_mem_left hz h'z

theorem initial_custody (xs : Table n) : Custody (area xs) (booked (n:=n) [] ++ [area xs]) := by
  constructor <;> simp [booked]
end AzizMackenzie.ExtractionMarks


