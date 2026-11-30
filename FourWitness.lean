import Mathlib

/-! Actual noncutter values of the four Core outputs in the fixed rational
density example constructed by four_round_witness.py. The current file
checks the arithmetic obstruction to every permutation on the first row;
the script separately checks the intervals, their densities, and marks. -/
namespace AzizMackenzie.FourWitness
abbrev A := Fin 4
abbrev I := Fin 3

def first (i : I) (j : A) : ℚ :=
  if i = 0 then if j = 0 then 3 else if j = 1 then 2 else if j = 2 then 1 else 1/2
  else if i = 1 then if j = 3 then 1/2 else 1
  else if j = 0 then 1/2 else if j = 1 then 4/5 else if j = 2 then 1 else 999/1000
def later (i : I) (j : A) : ℚ :=
  if i = 0 then if j = 0 then 3 else if j = 1 then 29/10 else if j = 2 then 1 else 1/2
  else if i = 1 then if j = 3 then 1/2 else 1
  else if j = 2 then 1 else 999/1000

/-- In every row, each threshold is C and every printed bonus is identical
to the same agent's bonus on each other row. -/
theorem raw_bonus : ∀ i : I,
    first i i.castSucc - first i 2 = later i i.castSucc - later i 2 := by decide +kernel

/-- Every printed row satisfies the criterion of Table 1, including row one. -/
theorem printed_row_passes : ∀ i : I,
    first i i.castSucc - first i 2 ≤ 3*(later i i.castSucc - later i 2) := by decide +kernel

/-- At the first row, any actual reassignment giving the significant piece
to a new noncutter fails an envy comparison across the four calls. -/
theorem no_first_permutation (p : A → A) (covers : Function.Surjective p)
    (moved : p 0 ≠ 0) (eligible : p 1 = 0 ∨ p 2 = 0) :
    ¬ (∀ (i : I) (j : A), first i (p j) + 3 * later i j ≤
      first i (p i.castSucc) + 3 * later i i.castSucc) := by
  intro ef
  rcases eligible with h | h
  · have others : ∀ j : A, j ≠ 0 → first 0 j ≤ 2 := by decide +kernel
    have c := ef 0 1
    change first 0 (p 1) + 3 * later 0 1 ≤ first 0 (p 0) + 3 * later 0 0 at c
    rw [h] at c
    change (3:ℚ) + 3*(29/10) ≤ first 0 (p 0) + 3*3 at c
    have b := others _ moved
    linarith
  · obtain ⟨j,hj⟩ := covers 2
    have jn : j ≠ 2 := by
      intro e
      subst j
      rw [h] at hj
      contradiction
    have rivals : ∀ k : A, k ≠ 2 → later 2 k = 999/1000 := by decide +kernel
    have c := ef 2 j
    change first 2 (p j) + 3 * later 2 j ≤ first 2 (p 2) + 3 * later 2 2 at c
    rw [hj,h,rivals j jn] at c
    change (1:ℚ) + 3*(999/1000) ≤ 1/2 + 3*1 at c
    norm_num at c

def swap (j : A) : A := if j = 0 then 1 else if j = 1 then 0 else j

/-- On each of the three later rows the simple swap succeeds for every
noncutter against every rival, including the cutter. The cutter keeps
a whole piece and remains envy-free in every row. -/
theorem later_swap : ∀ (i : I) (j : A),
    first i j + 2*later i j + later i (swap j) ≤
    first i i.castSucc + 2*later i i.castSucc + later i (swap i.castSucc) := by decide +kernel
end AzizMackenzie.FourWitness

