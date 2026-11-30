import PoolTables
import GoLeftPool
import ResidueTable

namespace AzizMackenzie.GoLeftPhysical
open Target Physical PhysicalTarget IntervalLists SuffixCut Set ExtractionMarks
variable {n : ℕ} {J : Type*} [DecidableEq J]

theorem area_mem_iff (t : Table n) (x : ℝ) :
    x ∈ area t ↔ ∃ c ∈ t, x ∈ PoolTables.cellArea c := by
  change x ∈ region _ ↔ _
  rw [region_mem]
  constructor
  · rintro ⟨_,h,hx⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact ⟨c,hc,hx⟩
  · rintro ⟨c,h,hx⟩
    exact ⟨c.ends,List.mem_map_of_mem h,hx⟩

theorem rawPool_separate (rows : List J) (t : J → Table n) (nodup : rows.Nodup)
    (validOrder : ∀ j ∈ rows, Ordered ((t j).map Cell.ends))
    (apart : ∀ j ∈ rows, ∀ k ∈ rows, j ≠ k → Disjoint (area (t j)) (area (t k))) :
    (rows.flatMap t).Pairwise (fun a b => Disjoint (PoolTables.cellArea a) (PoolTables.cellArea b)) := by
  induction rows with
  | nil => exact .nil
  | cons j js ih =>
    obtain ⟨outs,uniq⟩ := List.nodup_cons.mp nodup
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨PoolTables.component_disjoint _ (validOrder j List.mem_cons_self),?_,?_⟩
    · exact ih uniq (fun k hk => validOrder k (List.mem_cons_of_mem _ hk))
        (fun k hk l hl => apart k (List.mem_cons_of_mem _ hk) l (List.mem_cons_of_mem _ hl))
    · intro a ha b hb
      obtain ⟨k,hk,hb⟩ := List.mem_flatMap.mp hb
      apply (apart j List.mem_cons_self k (List.mem_cons_of_mem _ hk) (fun eq => outs (eq ▸ hk))).mono
      · exact fun z hz => (area_mem_iff _ z).mpr ⟨a,ha,hz⟩
      · exact fun z hz => (area_mem_iff _ z).mpr ⟨b,hb,hz⟩

noncomputable def poolTable (rows : Finset J) (t : J → Table n) : Table n :=
  PoolTables.normalize (rows.toList.flatMap t)

theorem poolTable_area (rows : Finset J) (t : J → Table n) :
    area (poolTable rows t) = pool rows (fun j => area (t j)) := by
  rw [poolTable,PoolTables.geometry]
  ext z
  rw [area_mem_iff,mem_pool]
  constructor
  · rintro ⟨c,hc,hz⟩
    obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp hc
    exact ⟨j,Finset.mem_toList.mp hj,(area_mem_iff _ z).mpr ⟨c,hc,hz⟩⟩
  · rintro ⟨j,hj,hz⟩
    obtain ⟨c,hc,hz⟩ := (area_mem_iff _ z).mp hz
    exact ⟨c,List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr hj,hc⟩,hz⟩

theorem poolTable_valid (p : Profile n) (rows : Finset J) (t : J → Table n)
    (v : ∀ j ∈ rows, TableValid (profileVal p) (t j)) : TableValid (profileVal p) (poolTable rows t) := by
  apply PoolTables.valid
  intro c hc
  obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp hc
  exact v j (Finset.mem_toList.mp hj) c hc

theorem poolTable_order (rows : Finset J) (t : J → Table n)
    (sorted : ∀ j ∈ rows, Ordered ((t j).map Cell.ends))
    (apart : (rows:Set J).PairwiseDisjoint (fun j => area (t j))) :
    Ordered ((poolTable rows t).map Cell.ends) := by
  apply PoolTables.sorted
  apply rawPool_separate _ t rows.nodup_toList
  · exact fun j hj => sorted j (Finset.mem_toList.mp hj)
  · exact fun j hj k hk ne => apart (Finset.mem_toList.mp hj) (Finset.mem_toList.mp hk) ne

theorem virtual_region (p : Profile n) (xs : Table n) (valid : TableValid (profileVal p) xs) :
    ResidueLift.region (ResidueLift.fromTable (fun _ => false) xs) = area xs := by
  ext z
  exact (ResidueLift.halfOpen_table p xs valid z).trans (area_mem_iff xs z).symm

/-- The only physical queries on a GoLeft round's selected strip pool are the
simulation of its strictly smaller Main call. Its participants are ranked by
the actual extraction order. -/
noncomputable def dividePool {m k b : ℕ} (who : Fin m → Fin n) (rows : Finset J)
    (t : J → Table n) (next : Allocation m → Program n b) (child : Program m k) : Program n (k*2+b) :=
  ResidueLift.runOn who (ResidueLift.fromTable (fun _ => false) (poolTable rows t)) next child

theorem dividePool_ok {m k b : ℕ} (p : Profile n) (who : Fin m → Fin n)
    (rows : Finset J) (t : J → Table n) (v : ∀ j ∈ rows, TableValid (profileVal p) (t j))
    (ord : ∀ j ∈ rows, Ordered ((t j).map Cell.ends))
    (apart : (rows:Set J).PairwiseDisjoint (fun j => area (t j)))
    (next : Allocation m → Program n b) (child : Program m k)
    (good : ∀ w : Profile m, Verified w child)
    (resume : ∀ a : Allocation m, Main.Division (pool rows fun j => area (t j)) (fun h => piece (a h)) →
      Main.EnvyFree (fun h => p.μ (who h)) (fun h => piece (a h)) → Verified p (next a)) :
    Verified p (dividePool who rows t next child) := by
  have val := poolTable_valid p rows t v
  have sorted := poolTable_order rows t ord apart
  apply ResidueLift.runOn_ok p who _ (ResidueLift.fromTable_sound p _ _ val sorted) next _ child (good _)
  intro a div envy
  rw [virtual_region p _ val,poolTable_area] at div
  exact resume a div envy

end AzizMackenzie.GoLeftPhysical

