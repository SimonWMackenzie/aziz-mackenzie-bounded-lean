import ExtractionFamilies
import GoLeftLayout
namespace AzizMackenzie.ExtractionMarks
open GoLeftControl Finset
variable {n N : ℕ}

def Common (rows : List (AssignedStrips n)) (pool : Finset (Fin N)) : Prop :=
  ∀ j ∈ pool, ∀ a ∈ pool, familyOrders rows j = familyOrders rows a

def Capacity (n : ℕ) := GoLeft.stock (Finset.univ : Finset (GoLeft.Attachment n))

theorem capacity_pos : 0 < Capacity n := GoLeft.stock_pos _

theorem enough_common {p : Target.Profile n} {f : ℝ} (hn : 5 ≤ n)
    (base : Bases (MainBounds.snapshots n) n) {xs rows tail}
    (path : PassPath p f (familyJobs base) [] xs (.success rows tail)) :
    ∃ pool : Finset (Fin (MainBounds.snapshots n)), pool.card = Capacity n ∧ Common rows pool := by
  obtain ⟨pool,card,common⟩ := isomorphic_success hn base path
  have fits : Capacity n ≤ pool.card := card ▸ GoLeft.original_snapshot_count hn
  obtain ⟨work,sub,sz⟩ := Finset.exists_subset_card_eq fits
  exact ⟨work,sz,fun j hj a ha => common j (sub hj) a (sub ha)⟩

def LargeWorking {N : ℕ} (rows : List (AssignedStrips n)) (s : Finset (Fin N)) : Prop :=
  s.card = Capacity n ∧ ∃ big : Finset (Fin N), big.card = n^(n^n) ∧ Common rows big ∧ s ⊆ big

theorem from_published_class {p : Target.Profile n} {f : ℝ} (hn : 5 ≤ n)
    (base : Bases (MainBounds.snapshots n) n) {xs rows tail}
    (path : PassPath p f (familyJobs base) [] xs (.success rows tail)) :
    ∃ work : Finset (Fin (MainBounds.snapshots n)), LargeWorking rows work := by
  obtain ⟨big,card,common⟩ := isomorphic_success hn base path
  have fits : Capacity n ≤ big.card := card ▸ GoLeft.original_snapshot_count hn
  obtain ⟨work,sub,sz⟩ := Finset.exists_subset_card_eq fits
  exact ⟨work,sz,big,card,common,sub⟩

/-- Choose the working rows from a common class of the full published size.
Only the recorded extraction orders enter this deterministic choice. -/
noncomputable def working (N : ℕ) (rows : List (AssignedStrips n)) : Finset (Fin N) := by
  classical
  exact if large : ∃ pool : Finset (Fin N), LargeWorking rows pool then large.choose
    else if h : ∃ pool : Finset (Fin N), pool.card = Capacity n ∧ Common rows pool then h.choose else ∅

theorem working_from_class {p : Target.Profile n} {f : ℝ} (hn : 5 ≤ n)
    (base : Bases (MainBounds.snapshots n) n) {xs rows tail}
    (path : PassPath p f (familyJobs base) [] xs (.success rows tail)) :
    LargeWorking rows (working (MainBounds.snapshots n) rows) := by
  have h := from_published_class hn base path
  simpa [working,h] using h.choose_spec

theorem working_spec {rows : List (AssignedStrips n)}
    (existsPool : ∃ pool : Finset (Fin N), pool.card = Capacity n ∧ Common rows pool) :
    (working N rows).card = Capacity n ∧ Common rows (working N rows) := by
  by_cases large : ∃ s : Finset (Fin N), LargeWorking rows s
  · obtain ⟨sz,big,_,common,sub⟩ := large.choose_spec
    rw [working,dif_pos large]
    exact ⟨sz,fun j hj a ha => common j (sub hj) a (sub ha)⟩
  · simpa [working,large,existsPool] using existsPool.choose_spec

theorem working_nonempty {rows : List (AssignedStrips n)}
    (enough : (working N rows).card = Capacity n) : (working N rows).Nonempty :=
  Finset.card_pos.mp (enough.symm ▸ capacity_pos)

end AzizMackenzie.ExtractionMarks

