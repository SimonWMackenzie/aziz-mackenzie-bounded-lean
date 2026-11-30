import ExtractionPassProof

namespace AzizMackenzie.ExtractionMarks
open Target Physical SuffixCut Set
variable {n : ℕ}

def packets (bs : List (Bundle n)) (tail : Table n) : List (Set ℝ) :=
  bs.map (fun b => area b.table) ++ [area tail]

def booked (prior : List (AssignedStrips n)) : List (Set ℝ) :=
  prior.flatMap fun row => row.bundles.map (fun b => area b.table)

theorem Carved.packet_bounds {p : Profile n} {R : Set ℝ} {lo ms bs tail}
    (h : Carved p R lo ms bs tail) (order : ms.Pairwise (fun a b => a.endpoint ≤ b.endpoint))
    (low : ∀ m ∈ ms, lo ≤ m.endpoint) :
    (packets bs tail).Pairwise Disjoint ∧
      (∀ A ∈ packets bs tail, A ⊆ R ∩ Ioi lo) ∧
      (∀ z, z ∈ R ∩ Ioi lo ↔ ∃ A ∈ packets bs tail, z ∈ A) := by
  induction h with
  | nil valid ord eq =>
    simp [packets,eq]
  | @cons lo m ms xs bs tail valid ord geom h ih =>
    have mo := List.pairwise_cons.mp order
    have inc := low m List.mem_cons_self
    obtain ⟨sep,inside,cover⟩ := ih mo.2 mo.1
    have nxt : packets (⟨m,xs⟩::bs) tail = area xs :: packets bs tail := rfl
    rw [nxt]
    refine ⟨List.pairwise_cons.mpr ⟨?_,sep⟩,?_,?_⟩
    · intro A hA
      apply disjoint_left.mpr
      intro z first later
      rw [geom] at first
      exact (not_lt_of_ge (show z ≤ m.endpoint from first.2.2)) (inside A hA later).2
    · intro A member z hz
      rcases List.mem_cons.mp member with rfl|member
      · rw [geom] at hz
        exact ⟨hz.1,hz.2.1⟩
      · have facts := inside A member hz
        exact ⟨facts.1,inc.trans_lt facts.2⟩
    · intro z
      constructor
      · rintro ⟨hR,hlo⟩
        by_cases le : z ≤ m.endpoint
        · exact ⟨_,List.mem_cons_self,geom ▸ ⟨hR,hlo,le⟩⟩
        · obtain ⟨A,ha,hz⟩ := (cover z).mp ⟨hR,lt_of_not_ge le⟩
          exact ⟨A,List.mem_cons_of_mem _ ha,hz⟩
      · rintro ⟨A,member,hz⟩
        rcases List.mem_cons.mp member with rfl|member
        · rw [geom] at hz
          exact ⟨hz.1,hz.2.1⟩
        · have facts := inside A member hz
          exact ⟨facts.1,inc.trans_lt facts.2⟩

structure Custody (U : Set ℝ) (bags : List (Set ℝ)) : Prop where
  separate : bags.Pairwise Disjoint
  covers : ∀ z, z ∈ U ↔ ∃ A ∈ bags, z ∈ A

theorem replace_custody {U R : Set ℝ} {old fresh : List (Set ℝ)}
    (past : Custody U (old ++ [R])) (separate : fresh.Pairwise Disjoint)
    (inside : ∀ A ∈ fresh, A ⊆ R) (covers : ∀ z, z ∈ R ↔ ∃ A ∈ fresh, z ∈ A) :
    Custody U (old ++ fresh) := by
  have prev := List.pairwise_append.mp past.separate
  refine ⟨List.pairwise_append.mpr ⟨prev.1,separate,?_⟩,?_⟩
  · intro A hA B hB
    exact (prev.2.2 A hA R (List.mem_singleton_self R)).mono_right (inside B hB)
  · intro z
    rw [past.covers]
    constructor
    · rintro ⟨A,hA,hz⟩
      rcases List.mem_append.mp hA with ho|single
      · exact ⟨A,List.mem_append_left _ ho,hz⟩
      · obtain rfl := List.mem_singleton.mp single
        obtain ⟨B,hm,hb⟩ := (covers z).mp hz
        exact ⟨B,List.mem_append_right _ hm,hb⟩
    · rintro ⟨A,hA,hz⟩
      rcases List.mem_append.mp hA with ho|hf
      · exact ⟨A,List.mem_append_left _ ho,hz⟩
      · exact ⟨R,List.mem_append_right _ (List.mem_singleton_self R),inside A hf hz⟩

def PassResult.bags : PassResult n → List (Set ℝ)
  | .success prior xs => booked prior ++ [area xs]
  | .dispute prior _ before c after xs => booked prior ++ packets (before ++ c::after) xs

theorem PassPath.custody {p : Profile n} {f : ℝ} {jobs prior xs out}
    (path : PassPath p f jobs prior xs out) (U : Set ℝ)
    (valid : TableValid (PhysicalTarget.profileVal p) xs)
    (old : Custody U (booked prior ++ [area xs])) : Custody U out.bags := by
  induction path with
  | finish => exact old
  | @more j js prior xs marks bs tail out issued accept path ih =>
    obtain ⟨sep,inside,covers⟩ := issued.tables.packet_bounds issued.sorted issued.nonneg
    rw [Set.inter_eq_left.mpr (area_pos valid)] at inside covers
    have shifted := replace_custody old sep inside covers
    apply ih issued.tables.tail_sound.1
    simpa [booked,packets,List.append_assoc] using shifted
  | @mixed j js prior xs marks bs tail before c after issued mix =>
    obtain ⟨sep,inside,covers⟩ := issued.tables.packet_bounds issued.sorted issued.nonneg
    rw [Set.inter_eq_left.mpr (area_pos valid)] at inside covers
    have shift := replace_custody old sep inside covers
    have shape : bs = before ++ c::after := by
      have describe {r : Fin n → ℝ} {bs : List (Bundle n)} {o : Outcome n}
          (steps : Checked f r bs o) :
          bs = (match o with | .success all => all | .dispute pre item rest => pre ++ item::rest) := by
        induction steps with
        | done => rfl
        | stop => rfl
        | @debit r t ts o _ _ ih => cases o <;> exact congrArg (List.cons _) ih
      exact describe mix
    simpa only [PassResult.bags,←shape] using shift

end AzizMackenzie.ExtractionMarks

