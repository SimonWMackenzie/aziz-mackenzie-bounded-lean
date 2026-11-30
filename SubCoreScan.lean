import SubCoreGood

namespace AzizMackenzie.SubCoreMachine
open Records
variable {n : ℕ}

def Eligible (log : Log n) (won : List (Hand n)) (k : Id n) (r : ℕ) : Prop :=
  ∃ e ∈ log, e.pair.2 = k ∧ e.record = some r ∧ hasAgent won e.pair.1 = false

theorem lookup_exists {log : Log n} {won : List (Hand n)} {k : Id n} {r : ℕ} :
    (lookupMark log won k r).isSome ↔ Eligible log won k r := by
  simp [lookupMark,Eligible,List.find?_isSome, Bool.and_eq_true,and_assoc]

theorem lookup_facts {log : Log n} {won : List (Hand n)} {k : Id n} {r} {h : Hand n}
    (got : lookupMark log won k r = some h) :
    h.label = k ∧ h.record = r ∧ hasAgent won h.agent = false ∧
    ∃ e ∈ log, e.pair = (h.agent,k) ∧ e.record = some r := by
  obtain ⟨e,found,eq⟩ := Option.map_eq_some_iff.mp got
  obtain rfl := eq
  have test := List.find?_some found
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at test
  exact ⟨rfl,rfl,test.2,e,List.mem_of_find?_eq_some found,
    Prod.ext rfl test.1.1,test.1.2⟩

theorem scan_present {w : World n} {log : Log n} {won : List (Hand n)} {k : Id n} :
    (rightmost w log won k).isSome ↔ ∃ r ∈ w.records.chain k, Eligible log won k r := by
  simp [rightmost,List.findSome?_isSome_iff,lookup_exists]

theorem scan_facts {w : World n} {phys} (valid : Valid w.records phys) {log : Log n}
    {won : List (Hand n)} {k : Id n} {h : Hand n} (got : rightmost w log won k = some h) :
    h.label = k ∧ h.record ∈ w.records.chain k ∧ hasAgent won h.agent = false ∧
    (∃ e ∈ log, e.pair = (h.agent,k) ∧ e.record = some h.record) ∧
    ∀ r ∈ w.records.chain k, Eligible log won k r → ∀ i,
      w.records.score i h.record ≤ w.records.score i r := by
  obtain ⟨pre,r,tail,shape,hit,excluded⟩ := List.findSome?_eq_some_iff.mp got
  obtain ⟨label,record,outsider,logged⟩ := lookup_facts hit
  have joined : r ∈ w.records.chain k := by
    apply List.mem_reverse.mp
    rw [shape]
    simp
  refine ⟨label,record.symm ▸ joined,outsider,record.symm ▸ logged,?_⟩
  intro j hj can i
  have memRev := List.mem_reverse.mpr hj
  rw [shape] at memRev
  have rank : (w.records.chain k).reverse.Pairwise (fun l u => w.records.Before u l) :=
    List.pairwise_reverse.mpr (valid.sorted k)
  rw [shape] at rank
  rcases List.mem_append.mp memRev with skipped | rest
  · have ok := lookup_exists.mpr can
    rw [excluded j skipped] at ok
    cases ok
  · rcases List.mem_cons.mp rest with rfl | more
    · rw [record]
    · rw [record]
      exact ((List.pairwise_cons.mp (List.pairwise_append.mp rank).2.1).1 _ more).2 i |>.le

end AzizMackenzie.SubCoreMachine
