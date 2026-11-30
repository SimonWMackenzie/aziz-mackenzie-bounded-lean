import GoLeftStart
import GoLeftExecution
import GoLeftAnchors
namespace AzizMackenzie.ExtractionMarks
open Target Physical SuffixCut GoLeftControl GoLeftPhysical
variable {n N q b : ℕ}

def Ready (names : Fin n → List (Fin n)) : Prop :=
  (∀ k, k ∉ names k) ∧ (∀ k, (names k).Nodup) ∧ ∃ k, (names k).length < n-1

def readyOrders {names : Fin n → List (Fin n)} (ready : Ready names) : Orders n :=
  ⟨names,ready.1,ready.2.1,ready.2.2⟩

def copies (n : ℕ) := 2*(n*(n-1))

theorem driver_bound (o : Orders n) :
    Tables.planCost q b (startPlan o).steps ≤ b + copies n * q := by
  rw [Tables.planCost_eq]
  have h := Nat.mul_le_mul_right (q*2) (startPlan_steps o)
  unfold copies
  nlinarith

theorem opening_size (pool : Finset (Fin N)) (sz : pool.card = Capacity n) (free : Table n) :
    (opening (Finset.univ : Finset ↥pool) free).live.card = GoLeft.stock (unused (fun _ : Fin n => 0)) := by
  simpa [opening,unused_zero,Capacity] using sz

noncomputable def execute (base : Bases N n) (rows : List (AssignedStrips n)) (tail : Table n)
    (child : ∀ m, 0 < m → m < n → Program m q)
    (next : (work : Finset (Fin N)) → (Fin n → List (Fin n)) → Fin n →
      Ledger (↥work) n → Program n b) : Program n (b+copies n*q) := by
  classical
  let work := working N rows
  by_cases admissible : work.card = Capacity n ∧ Common rows work
  · let one : ↥work := ⟨work.min' (working_nonempty admissible.1),Finset.min'_mem _ _⟩
    let selected := selectedRows rows work one admissible.2
    by_cases ready : Ready selected.order
    · let o := readyOrders ready
      exact embedBudget (driver_bound o) ((selected.tables base).runPlan o child (next work selected.order)
        (startPlan o) (opening Finset.univ (originalFree work rows tail))
        (opening_size work admissible.1 _) (fun _ => Nat.zero_le _))
    · exact .done (fun _ => [])
  · exact .done (fun _ => [])

end AzizMackenzie.ExtractionMarks
