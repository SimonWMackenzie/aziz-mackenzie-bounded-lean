import ConnectedRound
import CoreQueryCeiling

namespace AzizMackenzie.ConnectedCuts
open SubCoreMachine

private theorem ratio (n : ℕ) (ht : 2≤n) : (n+1)^n ≤ 3*n^n := by
  have pos : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have estimate : (1+(n:ℝ)⁻¹)^n ≤ 3 := calc
    (1+(n:ℝ)⁻¹)^n ≤ (Real.exp ((n:ℝ)⁻¹))^n := by
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp ((n:ℝ)⁻¹)
    _ = Real.exp 1 := by rw [←Real.exp_nat_mul]; simp [pos.ne']
    _ ≤ 3 := Real.exp_one_lt_three.le
  have mul := mul_le_mul_of_nonneg_right estimate (by positivity : (0:ℝ) ≤ (n:ℝ)^n)
  rw [←mul_pow,add_mul,one_mul,inv_mul_cancel₀ pos.ne'] at mul
  exact_mod_cast mul

private theorem depth_estimate (n : ℕ) (hn : 2≤n) (k : ℕ) :
    passes n (k+1)+1 ≤ (n+1)*(n*(n+1))^k := by
  induction k with
  | zero => simp [passes]
  | succ k ih =>
    rw [passes,pow_succ]
    nlinarith [Nat.mul_le_mul_right (n*(n+1)) ih]

theorem turn_ceiling (n : ℕ) (two : 2≤n) : 1+turnCost n ≤ (n^2)^(n+1) := by
  by_cases small : n=2
  · subst n; decide
  have three : 3≤n := by omega
  let d := n-2
  have d2 : n=d+2 := by dsimp [d]; omega
  have d1 : n-1=d+1 := by omega
  have depth := depth_estimate n two d
  have bulk : subCost n ≤ n^n*(n+1)^n := calc
    subCost n ≤ ((n+1)*(n*(n+1))^d)*quota n := by
      unfold subCost
      rw [d1]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = n^n*(n+1)^n := by
      have grow (a : ℕ) : a^n = a^d*a^2 := (congrArg (a ^ ·) d2).trans (pow_add a d 2)
      rw [grow n,grow (n+1),mul_pow]
      simp only [quota,pow_two]
      ring
  have sq : n^n*n^n=(n^2)^n := by rw [←mul_pow,pow_two]
  have marks : subCost n ≤ 3*((n^2)^n) := bulk.trans (by
    simpa [←sq,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left (n^n) (ratio n two))
  have square : n^2 ≤ (n^2)^n := by
    simpa using (Nat.pow_le_pow_right (by positivity : 0<n^2) (show 1≤n by omega))
  have extra : 1+n*n+(3*n)*(n+1) ≤ 6*n^2 := by nlinarith
  have nine : 9≤n^2 := by nlinarith
  unfold turnCost drawCost
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left ((n^2)^n) nine]

end AzizMackenzie.ConnectedCuts

