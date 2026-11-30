import ExtractionFamilies
namespace AzizMackenzie.ExtractionMarks
variable {n N : ℕ}

theorem distinct_keys (base : Bases N n) : ((familyJobs base).map key).Nodup := by
  rw [familyJobs,List.map_flatMap]
  change List.Pairwise (· ≠ ·) _
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j hj
    rw [List.map_map]
    apply (List.nodup_finRange n).map_on
    intro x hx y hy eq
    exact congrArg Prod.snd eq
  · apply (List.nodup_finRange N).imp
    intro j l ne a ha b hb eq
    obtain ⟨ja,hja,rfl⟩ := List.mem_map.mp ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hja
    obtain ⟨jb,hjb,rfl⟩ := List.mem_map.mp hb
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hjb
    exact ne (Fin.ext (congrArg Prod.fst eq))

theorem all_families {base : Bases N n} {rows : List (AssignedStrips n)}
    (complete : rows.map AssignedStrips.job = familyJobs base) (r : AssignedStrips n) (mem : r ∈ rows) :
    ∃ (j : Fin N) (k : Fin n), r = ⟨familyJob base j k,recorded j.val k rows⟩ := by
  have noDup : (rows.map (fun r => key r.job)).Nodup := by
    have h := distinct_keys base
    rw [←complete,List.map_map] at h
    exact h
  have jr := List.mem_map_of_mem (f:=AssignedStrips.job) mem
  rw [complete] at jr
  obtain ⟨j,_,jm⟩ := List.mem_flatMap.mp jr
  obtain ⟨k,_,identified⟩ := List.mem_map.mp jm
  exact ⟨j,k,List.inj_on_of_nodup_map noDup mem (lookup_family base rows complete j k)
    (congrArg key identified.symm)⟩
end AzizMackenzie.ExtractionMarks


