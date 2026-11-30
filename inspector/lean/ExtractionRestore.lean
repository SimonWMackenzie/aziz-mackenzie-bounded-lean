import ExtractionCustody
import GoLeftPoolQuery

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists GoLeftPhysical Set
variable {n : ℕ}

def returnsBefore (prior : List (AssignedStrips n)) (before : List (Bundle n)) : List (Table n) :=
  prior.flatMap (fun r => r.bundles.map Bundle.table) ++ before.map Bundle.table

def returnsAfter (after : List (Bundle n)) (tail : Table n) : List (Table n) :=
  after.map Bundle.table ++ [tail]

noncomputable def returnedTable (prior : List (AssignedStrips n)) (before after : List (Bundle n))
    (tail : Table n) := PoolTables.normalize (restored prior before after tail)

theorem restored_flatten (prior : List (AssignedStrips n)) (before after : List (Bundle n)) (tail : Table n) :
    restored prior before after tail = (returnsBefore prior before ++ returnsAfter after tail).flatten := by
  have rows : (prior.flatMap fun r => r.bundles.map Bundle.table).flatten = prior.flatMap (fun r => r.bundles.flatMap Bundle.table) := by
    induction prior with
    | nil => rfl
    | cons r rs ih => simp only [List.flatMap_cons,List.flatten_append,ih]; rfl
  simp only [restored,returnsBefore,returnsAfter,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,rows,List.append_assoc]
  rfl

theorem flat_area (ls : List (Table n)) (x : ℝ) :
    x ∈ area ls.flatten ↔ ∃ t ∈ ls, x ∈ area t := by
  rw [area_mem_iff]
  constructor
  · rintro ⟨c,h,hx⟩
    obtain ⟨t,ht,hc⟩ := List.mem_flatten.mp h
    exact ⟨t,ht,(area_mem_iff t x).mpr ⟨c,hc,hx⟩⟩
  · rintro ⟨t,ht,hx⟩
    obtain ⟨c,hc,hx⟩ := (area_mem_iff t x).mp hx
    exact ⟨c,List.mem_flatten.mpr ⟨t,ht,hc⟩,hx⟩

theorem opened_bags (prior : List (AssignedStrips n)) (j : Job n) (before : List (Bundle n))
    (cand : Bundle n) (after : List (Bundle n)) (tail : Table n) :
    (PassResult.dispute prior j before cand after tail).bags =
      ((returnsBefore prior before) ++ cand.table :: returnsAfter after tail).map area := by
  simp [PassResult.bags,booked,packets,returnsBefore,returnsAfter,List.map_flatMap,List.map_map,
    Function.comp_def,List.append_assoc]

theorem remove_part {ls rs : List (Table n)} {cand : Table n} {U : Set ℝ}
    (h : Custody U ((ls ++ cand::rs).map area)) :
    Disjoint (area cand) (area (ls++rs).flatten) ∧ area cand ∪ area (ls++rs).flatten = U ∧
    ((ls ++ rs).map area).Pairwise Disjoint := by
  have all := List.pairwise_append.mp (List.map_append ▸ h.separate)
  have right := List.pairwise_cons.mp all.2.1
  have sep (t : Table n) (ht : t ∈ ls++rs) : Disjoint (area cand) (area t) := by
    rcases List.mem_append.mp ht with hl|hr
    · exact (all.2.2 _ (List.mem_map_of_mem (f:=area) hl) _ List.mem_cons_self).symm
    · exact right.1 _ (List.mem_map_of_mem (f:=area) hr)
  refine ⟨disjoint_left.mpr (fun z hz hz' => ?_),?_,?_⟩
  · obtain ⟨t,ht,member⟩ := (flat_area _ z).mp hz'
    exact (sep t ht).notMem_of_mem_left hz member
  · ext z
    rw [h.covers]
    simp only [mem_union,flat_area,List.mem_append,List.mem_map,List.mem_cons,exists_or,
      or_and_right]
    aesop
  · rw [List.map_append,List.pairwise_append]
    exact ⟨all.1,right.2,fun _ ha _ hb => all.2.2 _ ha _ (List.mem_cons_of_mem _ hb)⟩

theorem normalized_restoration {U : Set ℝ} {prior : List (AssignedStrips n)} {j : Job n} {before after : List (Bundle n)} {cand : Bundle n} {tail : Table n}
    (h : Custody U (PassResult.dispute prior j before cand after tail).bags) :
    Disjoint (area cand.table) (area (returnedTable prior before after tail)) ∧
    area cand.table ∪ area (returnedTable prior before after tail) = U := by
  rw [opened_bags] at h
  obtain ⟨sep,cov,_⟩ := remove_part h
  simpa only [returnedTable,PoolTables.geometry,restored_flatten] using And.intro sep cov

theorem joined_order (ls : List (Table n)) (apart : (ls.map area).Pairwise Disjoint)
    (each : ∀ t ∈ ls, Ordered (t.map Cell.ends)) :
    Ordered ((PoolTables.normalize ls.flatten).map Cell.ends) := by
  apply PoolTables.sorted
  apply List.pairwise_flatten.mpr
  refine ⟨fun t ht => PoolTables.component_disjoint t (each t ht),?_⟩
  exact (List.pairwise_map.mp apart).imp fun {a b} sep c hc d hd =>
    sep.mono (fun z hz => (area_mem_iff a z).mpr ⟨c,hc,hz⟩)
      (fun z hz => (area_mem_iff b z).mpr ⟨d,hd,hz⟩)

end AzizMackenzie.ExtractionMarks



