import ExtractionTables

/-! Sorting a pool of already measured strips is a computation on reported
coordinates. A pooled call uses no new queries to put its residue in order. -/
namespace AzizMackenzie.PoolTables
open ExtractionMarks Physical PhysicalTarget IntervalLists SuffixCut Target Set
variable {n : ℕ}

def cellArea (c : Physical.Cell n) : Set ℝ := Ioc c.ends.1 c.ends.2

noncomputable def byStart (c d : Physical.Cell n) : Bool := decide (c.ends.1 ≤ d.ends.1)
noncomputable def nonemptyCells (t : Table n) := t.filter (fun c => decide (c.ends.1 < c.ends.2))
noncomputable def normalize (t : Table n) := (nonemptyCells t).mergeSort byStart

theorem mem_norm (t : Table n) (c : Physical.Cell n) : c ∈ normalize t ↔ c ∈ t ∧ c.ends.1 < c.ends.2 := by
  have perm : (normalize t).Perm (nonemptyCells t) := List.mergeSort_perm _ _
  rw [perm.mem_iff]
  simp [nonemptyCells]

theorem valid (p : Profile n) (t : Table n) (v : TableValid (profileVal p) t) :
    TableValid (profileVal p) (normalize t) := fun c h => v c ((mem_norm t c).mp h).1

theorem geometry (t : Table n) : area (normalize t) = area t := by
  ext x
  change x ∈ region _ ↔ x ∈ region _
  rw [region_mem,region_mem]
  constructor
  · rintro ⟨_,h,hx⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact ⟨c.ends,List.mem_map.mpr ⟨c,((mem_norm t c).mp hc).1,rfl⟩,hx⟩
  · rintro ⟨_,h,hx⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    exact ⟨c.ends,List.mem_map.mpr ⟨c,(mem_norm t c).mpr ⟨hc,hx.1.trans_le hx.2⟩,rfl⟩,hx⟩

private theorem sorted_apart (t : Table n) (pos : ∀ c ∈ t, c.ends.1 < c.ends.2)
    (starts : t.Pairwise (fun a b => a.ends.1 ≤ b.ends.1))
    (separate : t.Pairwise (fun a b => Disjoint (cellArea a) (cellArea b))) :
    Ordered (t.map Cell.ends) := by
  induction t with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨byStart,csStart⟩ := List.pairwise_cons.mp starts
    obtain ⟨apart,csSep⟩ := List.pairwise_cons.mp separate
    apply List.pairwise_cons.mpr
    constructor
    · intro e he
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      by_contra! overlap
      let z := min c.ends.2 d.ends.2
      have dz : d.ends.1 < z := lt_min overlap (pos d (List.mem_cons_of_mem _ hd))
      exact (apart d hd).notMem_of_mem_left (a := z) ⟨(byStart d hd).trans_lt dz,min_le_left _ _⟩
        ⟨dz,min_le_right _ _⟩
    · exact ih (fun d hd => pos d (List.mem_cons_of_mem _ hd)) csStart csSep

theorem sorted (t : Table n) (sep : t.Pairwise (fun a b => Disjoint (cellArea a) (cellArea b))) :
    Ordered ((normalize t).map Cell.ends) := by
  have perm : (normalize t).Perm (nonemptyCells t) := List.mergeSort_perm _ _
  have transB (a b c : Physical.Cell n) : byStart a b → byStart b c → byStart a c := by
    simp only [byStart,decide_eq_true_eq]
    exact le_trans
  have totalB (a b : Physical.Cell n) : byStart a b || byStart b a := by
    simp only [Bool.or_eq_true,byStart,decide_eq_true_eq]
    exact le_total _ _
  apply sorted_apart (normalize t) (fun c hc => ((mem_norm t c).mp hc).2)
    ((List.pairwise_mergeSort transB totalB _).imp fun ab => of_decide_eq_true ab)
  exact (perm.pairwise_iff (fun h => h.symm)).mpr (sep.sublist (List.filter_sublist ..))

theorem component_disjoint (t : Table n) (ord : Ordered (t.map Cell.ends)) :
    t.Pairwise (fun a b => Disjoint (cellArea a) (cellArea b)) := by
  have seq := List.pairwise_map.mp ord
  exact seq.imp fun {a b} hab => disjoint_left.mpr fun z ha hb =>
    (not_lt_of_ge ((show z ≤ a.ends.2 from ha.2).trans hab)) hb.1

end AzizMackenzie.PoolTables


