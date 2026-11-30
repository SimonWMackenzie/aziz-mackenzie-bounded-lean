import ExtractionScan
import ExtractionOrder

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists

/-- The base allocation remains fixed throughout all attempts. -/
structure Job (n : ℕ) where
  snapshot : ℕ
  owner : Fin n
  bonus : Fin n → ℝ

structure AssignedStrips (n : ℕ) where
  job : Job n
  bundles : List (Bundle n)

inductive PassResult (n : ℕ) where
  | success (families : List (AssignedStrips n)) (tail : Table n)
  | dispute (families : List (AssignedStrips n)) (job : Job n)
      (before : List (Bundle n)) (candidate : Bundle n) (after : List (Bundle n)) (tail : Table n)

/-- Restore earlier extractions on all labels. The disputed cake itself is held apart. -/
def restored {n : ℕ} (prior : List (AssignedStrips n)) (before after : List (Bundle n))
    (tail : Table n) : Table n :=
  (prior.flatMap fun row => row.bundles.flatMap Bundle.table) ++
    before.flatMap Bundle.table ++ after.flatMap Bundle.table ++ tail

noncomputable def requesters (f : ℝ) (j : Job n) (t : Table n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (i ≠ j.owner ∧ j.bonus i < f*amount i t)

theorem requester_iff (f : ℝ) (j : Job n) (t : Table n) (i : Fin n) :
    i ∈ requesters f j t ↔ i ≠ j.owner ∧ j.bonus i < f*amount i t := by
  simp [requesters]

theorem requesters_length (f : ℝ) (j : Job n) (t : Table n) :
    (requesters f j t).length ≤ n := by
  simpa [requesters] using List.length_filter_le
    (fun i : Fin n => decide (i ≠ j.owner ∧ j.bonus i < f*amount i t)) (List.finRange n)

theorem requesters_unique (f : ℝ) (j : Job n) (t : Table n) :
    (requesters f j t).Nodup :=
  (List.nodup_finRange n).filter _

theorem requester_count (f : ℝ) (j : Job n) (t : Table n) :
    (requesters f j t).length ≤ n-1 := by
  classical
  have sub : (requesters f j t).toFinset ⊆ Finset.univ.erase j.owner := by
    intro i hi
    exact Finset.mem_erase.mpr ⟨((requester_iff f j t i).mp (List.mem_toFinset.mp hi)).1,Finset.mem_univ _⟩
  simpa [List.toFinset_card_of_nodup (requesters_unique f j t),
    Finset.card_erase_of_mem (Finset.mem_univ j.owner)] using Finset.card_le_card sub

def embedBudget {n k l : ℕ} (h : k ≤ l) (p : Program n k) : Program n l :=
  cast (congrArg (Program n) (show (l-k)+k=l by omega)) (CompileTrim.liftBy (l-k) p)

theorem embedBudget_ok {n k l : ℕ} (h : k ≤ l) {p : Program n k} {v : Profile n}
    (ok : Verified v p) : Verified v (embedBudget h p) := by
  have castChecked {a b : ℕ} (e : a=b) (p : Program n a) (hp : Verified v p) :
      Verified v (cast (congrArg (Program n) e) p) := by cases e; exact hp
  exact castChecked (show (l-k)+k=l by omega) _ (CompileTrim.liftBy_ok v (l-k) p ok)

def batchBudget (n b : ℕ) := b + (n-1)*(n+1)

noncomputable def oneJob {n b : ℕ} (f : ℝ) (j : Job n) (xs : Table n)
    (next : List (Bundle n) → Table n → Program n b) : Program n (batchBudget n b) :=
  embedBudget (by
    rw [mark_cost]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (requester_count f j xs)) _)
    (batch xs j.bonus (requesters f j xs) next)

def passBudget (n b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => batchBudget n (passBudget n b k)

theorem reserveForRest (n b k : ℕ) : b ≤ passBudget n b k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Nat.le_add_right _ _)

/-- Run every named extraction in chronological order. A mixed test returns
immediately, with all the physical cell lists needed for Discrepancy. -/
noncomputable def attempt {n b : ℕ} (f : ℝ) (next : PassResult n → Program n b) :
    (jobs : List (Job n)) → List (AssignedStrips n) → Table n → Program n (passBudget n b jobs.length)
  | [], prior, xs => next (.success prior xs)
  | j::js, prior, xs => oneJob f j xs fun bundles tail =>
    match inspect f (fun i => amount i xs) bundles with
    | .success accepted => attempt f next js (prior ++ [⟨j,accepted⟩]) tail
    | .dispute before candidate after =>
      embedBudget (reserveForRest n b js.length)
        (next (.dispute prior j before candidate after tail))

/-- The cut budget covers the entire pass even if some marks are made on a label
whose later strip triggers a dispute. -/
theorem passBudget_eq (n b k : ℕ) : passBudget n b k = b + k*(n-1)*(n+1) := by
  induction k with
  | zero => simp [passBudget]
  | succ k ih =>
    rw [passBudget,batchBudget,ih]
    ring

end AzizMackenzie.ExtractionMarks

