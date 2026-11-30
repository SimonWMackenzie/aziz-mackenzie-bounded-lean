import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Counting trims in SubCore

A padding subtree of cost zero means no call was made. A final insertion
in a call with `k+2` agents uses the prefix on `k+1` agents, up to one
while-loop call of each distinct size `1,...,k`, and one final recursive
call of size at most `k+1`. Each of the `k+2` participants can mark at
most `k+1` contested pieces. The relation encodes these control-flow
counts only; it does not impose a bound on a whole subtree as a premise.
-/
namespace AzizMackenzie.Complexity

open Finset

inductive TrimTrace : ℕ → ℕ → Prop where
  | skip (n : ℕ) : TrimTrace n 0
  | insert (k r p f localCuts : ℕ) (w : ℕ → ℕ)
      (previous : TrimTrace (k + 1) p) (finalCall : TrimTrace r f)
      (finalSize : r ≤ k + 1)
      (whileCalls : ∀ j, j < k → TrimTrace (j + 1) (w j))
      (localBound : localCuts ≤ (k + 2) * (k + 1)) :
      TrimTrace (k + 2) (p + f + (∑ j ∈ range k, w j) + localCuts)

private theorem power_sum (k : ℕ) :
    2 * (∑ j ∈ range k, 3 ^ (j + 1)) + 3 = 3 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ]
    change 2 * ((∑ j ∈ range k, 3 ^ (j + 1)) + 3 ^ (k + 1)) + 3 = 3 ^ ((k + 1) + 1)
    rw [pow_succ (3 : ℕ) (k + 1)]
    omega

private theorem cost_growth (k : ℕ) :
    2 * ((k + 2) * (k + 1)) ≤ 3 ^ (k + 1) + 3 := by
  cases k with
  | zero => decide
  | succ k =>
    induction k with
    | zero => decide
    | succ k ih =>
      change 2 * ((k + 4) * (k + 3)) ≤ 3 ^ ((k + 2) + 1) + 3
      change 2 * ((k + 3) * (k + 2)) ≤ 3 ^ (k + 2) + 3 at ih
      rw [pow_succ]
      nlinarith

/-- Uniform over the choices of participating agents, number of available
pieces, and which sizes of recursive call actually occur. -/
theorem trim_bound {n q : ℕ} (run : TrimTrace n q) : q ≤ 3 ^ n := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    cases run with
    | skip => exact Nat.zero_le _
    | insert k r p f localCuts w previous finalCall finalSize whileCalls localBound =>
      have hp : p ≤ 3 ^ (k + 1) := ih (k + 1) (by omega) previous
      have hf : f ≤ 3 ^ (k + 1) :=
        (ih r (by omega) finalCall).trans (Nat.pow_le_pow_right (by decide) finalSize)
      have hw : (∑ j ∈ range k, w j) ≤ ∑ j ∈ range k, 3 ^ (j + 1) := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        exact ih (j + 1) (by omega) (whileCalls j hj')
      have hg := power_sum k
      have hc := cost_growth k
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      omega

/-- Includes one amortised initial whole-cake evaluation per round, a
conservative n² extra allowance for piece evaluations, and the recording
cost of every new physical cut across all n agents. A ConnectedPieces
round decomposes a residue of normalized value at most 1 into pieces of
value 1/(3n), so it creates at most 3n such pieces. -/
def roundBudget (n : ℕ) : ℕ :=
  1 + n ^ 2 + (n + 1) * (3 * n + 3 ^ (n - 1))

theorem roundBudget_le {n : ℕ} (hn : 2 ≤ n) :
    roundBudget n ≤ (n ^ 2) ^ (n + 1) := by
  have h2 : n + 1 ≤ n ^ 2 := by nlinarith
  have h3 : 3 ≤ n ^ 2 := by omega
  have hpow : n ^ 2 ≤ (n ^ 2) ^ (n - 1) := by
    calc
      n ^ 2 = (n ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hbase := Nat.pow_le_pow_left h3 (n - 1)
  have hlin : 3 * n + 2 ≤ 2 * n ^ 2 := by nlinarith
  have hblock : 2 + (3 * n + 3 ^ (n - 1)) ≤ (n ^ 2) ^ n := by
    calc
      _ ≤ 3 * (n ^ 2) ^ (n - 1) := by omega
      _ ≤ (n ^ 2) * (n ^ 2) ^ (n - 1) := Nat.mul_le_mul_right _ h3
      _ = (n ^ 2) ^ n := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc
    roundBudget n ≤ (n ^ 2) * (2 + (3 * n + 3 ^ (n - 1))) := by
      unfold roundBudget
      have hmul := Nat.mul_le_mul_right (3 * n + 3 ^ (n - 1)) h2
      nlinarith
    _ ≤ (n ^ 2) * (n ^ 2) ^ n := Nat.mul_le_mul_left _ hblock
    _ = (n ^ 2) ^ (n + 1) := by rw [pow_succ (n ^ 2) n, mul_comm]

/-- Physical Core queries: n−1 cuts by the specified cutter, and at most
one cut plus n recording evaluations per SubCore trim. -/
theorem core_queries {n t : ℕ} (hn : 2 ≤ n) (run : TrimTrace (n - 1) t) :
    n ^ 2 + (n + 1) * (n - 1 + t) ≤ (n ^ 2) ^ (n + 1) := by
  have ht := trim_bound run
  have hsum : n - 1 + t ≤ 3 * n + 3 ^ (n - 1) := by omega
  have hmul := Nat.mul_le_mul_left (n + 1) hsum
  apply le_trans _ (roundBudget_le hn)
  unfold roundBudget
  omega

/-- Disjoint cutter portions of value `unit` fit in the original cake,
whose value is `3n` such units. This allows arbitrary totals once positive
(or the public uniform surrogate has been chosen). -/
theorem portion_count {n d : ℕ} {unit total : ℝ} (hu : 0 < unit)
    (partition : 3 * (n : ℝ) * unit = total) (paid : (d : ℝ) * unit ≤ total) :
    d ≤ 3 * n := by
  have h : (d : ℝ) ≤ 3 * (n : ℝ) := by
    apply (mul_le_mul_iff_left₀ hu).mp
    simpa only [partition] using paid
  exact_mod_cast h
/-- ConnectedPieces with at most 3n decomposition cuts in this round.
The unit accounts for one of the n preliminary normalisation queries. -/
theorem connected_round_queries {n d t : ℕ} (hn : 2 ≤ n) (hd : d ≤ 3 * n)
    (run : TrimTrace (n - 1) t) :
    1 + n ^ 2 + (n + 1) * (d + t) ≤ (n ^ 2) ^ (n + 1) := by
  have hboth := Nat.add_le_add hd (trim_bound run)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left (n + 1) hboth) (1 + n ^ 2)).trans
    (roundBudget_le hn)

/-- At most n rounds with the preceding individual bounds. -/
theorem sweep_queries {n rounds : ℕ} (hr : rounds ≤ n) (cost : ℕ → ℕ)
    (hc : ∀ i < rounds, cost i ≤ (n ^ 2) ^ (n + 1)) :
    (∑ i ∈ range rounds, cost i) ≤ n ^ 3 * (n ^ 2) ^ n := by
  calc
    _ ≤ ∑ _ ∈ range rounds, (n ^ 2) ^ (n + 1) :=
      sum_le_sum fun i hi => hc i (mem_range.mp hi)
    _ = rounds * (n ^ 2) ^ (n + 1) := by simp
    _ ≤ n * (n ^ 2) ^ (n + 1) := Nat.mul_le_mul_right _ hr
    _ = n ^ 3 * (n ^ 2) ^ n := by rw [pow_succ (n ^ 2) n]; ring

end AzizMackenzie.Complexity
