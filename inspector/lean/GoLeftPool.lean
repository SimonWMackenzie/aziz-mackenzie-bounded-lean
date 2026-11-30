import Main

/-! # Physical pooled payments and frozen pieces in GoLeft

A recursive division partitions the union of the newly exposed strips on the
second set of discarded snapshots.  A participant's new bank is the physical
union of his old bank, his pieces on all discarded snapshots, and his payout.
This produces the two accounting equalities for one observer and comparator.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace AzizMackenzie.GoLeftPhysical

variable {X J : Type*} [MeasurableSpace X]

/-- A finite union of physically selected rows. -/
def pool (rows : Finset J) (part : J → Set X) : Set X := ⋃ j ∈ rows, part j

theorem pool_value (μ : Measure X) [IsFiniteMeasure μ] (rows : Finset J)
    (part : J → Set X) (separate : (rows : Set J).PairwiseDisjoint part)
    (measured : ∀ j ∈ rows, MeasurableSet (part j)) :
    μ.real (pool rows part) = rows.sum (fun j => μ.real (part j)) :=
  measureReal_biUnion_finset separate measured

/-- Only ranks strictly below the number of recursive participants receive a
payout. Outside ranks have the empty physical set. -/
def paidSet {q : ℕ} (share : Fin q → Set X) (p : ℕ) : Set X :=
  if h : p < q then share ⟨p,h⟩ else ∅

theorem mem_pool (rows : Finset J) (part : J → Set X) (z : X) :
    z ∈ pool rows part ↔ ∃ j ∈ rows, z ∈ part j := by simp [pool]

theorem paidSet_within {q : ℕ} {cake : Set X} {share : Fin q → Set X}
    (d : AzizMackenzie.Main.Division cake share) (p : ℕ) :
    paidSet share p ⊆ cake := by
  by_cases hp : p < q
  · simpa [paidSet, hp] using d.within ⟨p,hp⟩
  · simp [paidSet, hp]

theorem paidSet_measurable {q : ℕ} {cake : Set X} {share : Fin q → Set X}
    (d : AzizMackenzie.Main.Division cake share) (p : ℕ) :
    MeasurableSet (paidSet share p) := by
  by_cases hp : p < q
  · simpa [paidSet, hp] using d.measurable ⟨p,hp⟩
  · simp [paidSet, hp]

def paidValue (μ : Measure X) {q : ℕ} (share : Fin q → Set X) (p : ℕ) : ℝ :=
  μ.real (paidSet share p)

theorem paidValue_nonneg (μ : Measure X) {q : ℕ} (share : Fin q → Set X) (p : ℕ) :
    0 ≤ paidValue μ share p := measureReal_nonneg

@[simp] theorem paidValue_fin (μ : Measure X) {q : ℕ} (share : Fin q → Set X) (p : Fin q) :
    paidValue μ share p.val = μ.real (share p) := by
  simp [paidValue, paidSet, p.isLt]

theorem paidValue_fair (μ : Measure X) {q : ℕ} (share : Fin q → Set X)
    (i : Fin q) (fair : ∀ j, μ.real (share j) ≤ μ.real (share i))
    (p : ℕ) (hp : p < q) :
    paidValue μ share p ≤ paidValue μ share i.val := by
  simpa [paidValue, paidSet, hp, i.isLt] using fair ⟨p,hp⟩

/-- The physical fragments between the old and new prefix are pooled once.
Any complete recursive partition of that pool accounts for its total value
exactly, including zero-valued or empty strips. -/
theorem division_sum (μ : Measure X) [IsFiniteMeasure μ]
    (rows : Finset J) (before after : J → Set X)
    (nested : ∀ j ∈ rows, before j ⊆ after j)
    (mb : ∀ j ∈ rows, MeasurableSet (before j))
    (ma : ∀ j ∈ rows, MeasurableSet (after j))
    (disj : (rows : Set J).PairwiseDisjoint (fun j => after j \ before j))
    {q : ℕ} (share : Fin q → Set X)
    (division : AzizMackenzie.Main.Division (pool rows (fun j => after j \ before j)) share) :
    (Finset.range q).sum (paidValue μ share) =
      rows.sum (fun j => μ.real (after j) - μ.real (before j)) := by
  calc
    _ = ∑ p : Fin q, paidValue μ share p.val :=
      (Fin.sum_univ_eq_sum_range (paidValue μ share) q).symm
    _ = ∑ p : Fin q, μ.real (share p) := by simp
    _ = μ.real (⋃ p, share p) := (measureReal_iUnion_fintype division.disjoint division.measurable).symm
    _ = μ.real (pool rows (fun j => after j \ before j)) := congrArg μ.real division.covers
    _ = ∑ j ∈ rows, μ.real (after j \ before j) :=
      pool_value μ rows _ disj (fun j hj => (ma j hj).diff (mb j hj))
    _ = _ := Finset.sum_congr rfl (fun j hj => measureReal_diff (nested j hj) (mb j hj))

/-- Physical ingredients for one participant's deposit into the frozen
allocation. Disjointness is required only within that participant's bundle.
Every component is still a set of physical points. -/
structure Deposit (rows : Finset J) (bank : Set X) (awards : J → Set X) (pay : Set X) : Prop where
  frozen_separate : (rows : Set J).PairwiseDisjoint awards
  frozen_measurable : ∀ j ∈ rows, MeasurableSet (awards j)
  bank_separate : Disjoint bank (pool rows awards)
  pay_separate : Disjoint (bank ∪ pool rows awards) pay
  pay_measurable : MeasurableSet pay

/-- The old bank is outside every active row. Different rows have disjoint
supports. In a single selected row the newly shared strip is outside the
old award. These physical conditions, together with the child's partition of
the strip pool, imply all the deposit disjointness conditions for any rank. -/
theorem deposit_of_rows (rows shared : Finset J) (subset : shared ⊆ rows)
    (bank : Set X) (support awards fresh : J → Set X)
    (row_disjoint : (rows : Set J).PairwiseDisjoint support)
    (outside : ∀ j ∈ rows, Disjoint bank (support j))
    (ha : ∀ j ∈ rows, awards j ⊆ support j)
    (hf : ∀ j ∈ shared, fresh j ⊆ support j)
    (fresh_award : ∀ j ∈ shared, Disjoint (awards j) (fresh j))
    (ma : ∀ j ∈ rows, MeasurableSet (awards j))
    {q : ℕ} (share : Fin q → Set X)
    (part : AzizMackenzie.Main.Division (pool shared fresh) share) (p : ℕ) :
    Deposit rows bank awards (paidSet share p) := by
  classical
  refine ⟨?_, ma, ?_, ?_, paidSet_measurable part p⟩
  · intro j hj k hk hne
    exact (row_disjoint hj hk hne).mono (ha j hj) (ha k hk)
  · apply Set.disjoint_left.mpr
    intro z hz hpool
    obtain ⟨j,hj,haward⟩ := (mem_pool _ _ _).mp hpool
    exact (outside j hj).notMem_of_mem_left hz (ha j hj haward)
  · apply Set.disjoint_left.mpr
    intro z hz hpay
    obtain ⟨k,hk,hfresh⟩ := (mem_pool _ _ _).mp (paidSet_within part p hpay)
    rcases hz with hb | hpool
    · exact (outside k (subset hk)).notMem_of_mem_left hb (hf k hk hfresh)
    · obtain ⟨j,hj,haward⟩ := (mem_pool _ _ _).mp hpool
      by_cases h : j = k
      · subst j
        exact (fresh_award k hk).notMem_of_mem_left haward hfresh
      · exact (row_disjoint hj (subset hk) h).notMem_of_mem_left
          (ha j hj haward) (hf k hk hfresh)

def afterDeposit (rows : Finset J) (bank : Set X) (awards : J → Set X) (pay : Set X) : Set X :=
  (bank ∪ pool rows awards) ∪ pay

/-- Depositing the pieces of removed rows cannot touch a surviving row,
even after the recursive sharing. This maintains the separation of the bank
from every live row for the next attachment. -/
theorem afterDeposit_disjoint_survivor (live removed shared : Finset J)
    (removed_live : removed ⊆ live) (shared_removed : shared ⊆ removed)
    (bank : Set X) (support awards fresh : J → Set X)
    (row_disjoint : (live : Set J).PairwiseDisjoint support)
    (outside : ∀ j ∈ live, Disjoint bank (support j))
    (ha : ∀ j ∈ removed, awards j ⊆ support j)
    (hf : ∀ j ∈ shared, fresh j ⊆ support j)
    {q : ℕ} {share : Fin q → Set X}
    (part : AzizMackenzie.Main.Division (pool shared fresh) share) (p : ℕ)
    (k : J) (hk : k ∈ live) (survived : k ∉ removed) :
    Disjoint (afterDeposit removed bank awards (paidSet share p)) (support k) := by
  have cross (j : J) (hj : j ∈ removed) : Disjoint (support j) (support k) :=
    row_disjoint (removed_live hj) hk (fun he => survived (he ▸ hj))
  apply Set.disjoint_left.mpr
  intro z hz hold
  rcases hz with (hb | haward) | hpay
  · exact (outside k hk).notMem_of_mem_left hb hold
  · obtain ⟨j,hj,hs⟩ := (mem_pool _ _ _).mp haward
    exact (cross j hj).notMem_of_mem_left (ha j hj hs) hold
  · obtain ⟨j,hj,hs⟩ := (mem_pool _ _ _).mp (paidSet_within part p hpay)
    exact (cross j (shared_removed hj)).notMem_of_mem_left (hf j hj hs) hold

theorem deposit_value (μ : Measure X) [IsFiniteMeasure μ]
    {rows : Finset J} {bank pay : Set X} {awards : J → Set X}
    (d : Deposit rows bank awards pay) :
    μ.real (afterDeposit rows bank awards pay) =
      μ.real bank + rows.sum (fun j => μ.real (awards j)) + μ.real pay := by
  rw [afterDeposit, measureReal_union d.pay_separate d.pay_measurable,
    measureReal_union d.bank_separate (Finset.measurableSet_biUnion rows d.frozen_measurable),
    pool_value μ rows awards d.frozen_separate d.frozen_measurable]

/-- Actual deposits imply the change in physical gain used by the reserve
table. Each removed row contributes its real value difference exactly once;
the final two summands charge the two rank-indexed physical payouts. -/
theorem settlement (μ : Measure X) [IsFiniteMeasure μ] [DecidableEq J]
    (first second : Finset J) (distinct : Disjoint first second)
    (own oldTarget : Set X) (ownRow targetRow : J → Set X)
    {q : ℕ} (share : Fin q → Set X) (o a : ℕ)
    (do' : Deposit (first ∪ second) own ownRow (paidSet share o))
    (da : Deposit (first ∪ second) oldTarget targetRow (paidSet share a)) :
    μ.real (afterDeposit (first ∪ second) own ownRow (paidSet share o)) -
      μ.real (afterDeposit (first ∪ second) oldTarget targetRow (paidSet share a)) =
      (μ.real own - μ.real oldTarget) +
        (first.sum (fun j => μ.real (ownRow j) - μ.real (targetRow j)) +
         second.sum (fun j => μ.real (ownRow j) - μ.real (targetRow j))) +
        (if o < q then paidValue μ share o else 0) -
        (if a < q then paidValue μ share a else 0) := by
  have paid (p : ℕ) :
      (if p < q then paidValue μ share p else 0) = μ.real (paidSet share p) := by
    by_cases h : p < q <;> simp [h, paidValue, paidSet]
  rw [deposit_value μ do', deposit_value μ da, paid o, paid a]
  simp only [Finset.sum_union distinct, Finset.sum_sub_distrib]
  ring

end AzizMackenzie.GoLeftPhysical

