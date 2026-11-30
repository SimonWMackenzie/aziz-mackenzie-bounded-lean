import SubCoreProgram
import Mathlib.Analysis.Complex.ExponentialBounds

namespace AzizMackenzie.SubCoreMachine

private theorem successor_power (n : ℕ) (hn : 2 ≤ n) : (n+1)^n ≤ 3*n^n := by
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have one : (1+(n:ℝ)⁻¹)^n ≤ Real.exp 1 := by
    calc
      (1+(n:ℝ)⁻¹)^n ≤ (Real.exp ((n:ℝ)⁻¹))^n := by
        apply pow_le_pow_left₀ (by positivity)
        simpa [add_comm] using Real.add_one_le_exp ((n:ℝ)⁻¹)
      _ = Real.exp 1 := by rw [←Real.exp_nat_mul]; simp [pos.ne']
  have small := one.trans Real.exp_one_lt_three.le
  have label : ((n:ℝ)+1)^n ≤ 3*(n:ℝ)^n := by
    calc
      ((n:ℝ)+1)^n = ((1+(n:ℝ)⁻¹)*(n:ℝ))^n := by rw [add_mul,one_mul,inv_mul_cancel₀ pos.ne']
      _ = (1+(n:ℝ)⁻¹)^n*(n:ℝ)^n := mul_pow .. 
      _ ≤ 3*(n:ℝ)^n := mul_le_mul_of_nonneg_right small (by positivity)
  exact_mod_cast label

private theorem passes_estimate (n : ℕ) (hn : 2 ≤ n) (d : ℕ) :
    passes n (d+1) + 1 ≤ (n+1)*(n*(n+1))^d := by
  induction d with
  | zero => simp [passes]
  | succ d ih =>
    rw [passes,pow_succ]
    nlinarith [Nat.mul_le_mul_right (n*(n+1)) ih]

/-- The physical interpreter can use depth n−1. Its syntactic tree index
then fits the paper's stated allowance even on branches with malformed replies. -/
theorem physical_query_ceiling (n : ℕ) (hn : 2 ≤ n) :
    passes n (n-1)*quota n + (n-1)*(n+1) ≤ (n^2)^(n+1) := by
  let d := n-2
  have d2 : n = d+2 := by dsimp [d]; omega
  have d1 : n-1 = d+1 := by omega
  have h := passes_estimate n hn d
  have first : passes n (n-1)*quota n ≤ n^n*(n+1)^n := by
    rw [d1]
    calc
      passes n (d+1)*quota n ≤ ((n+1)*(n*(n+1))^d)*quota n :=
        Nat.mul_le_mul_right _ (by omega)
      _ = n^n*(n+1)^n := by
        have expand (a : ℕ) : a^n = a^d*a^2 := (congrArg (a ^ ·) d2).trans (pow_add a d 2)
        rw [expand n,expand (n+1),mul_pow]
        simp only [quota,pow_two]
        ring
  have b := Nat.mul_le_mul_left (n^n) (successor_power n hn)
  have sq : n^n*n^n = (n^2)^n := by rw [←mul_pow,pow_two]
  have per : n^n*(n+1)^n ≤ 3*((n^2)^n) := by simpa [←sq,Nat.mul_left_comm,Nat.mul_assoc] using b
  have two : n^2 ≤ (n^2)^n := by
    simpa using (Nat.pow_le_pow_right (by positivity : 0 < n^2) (show 1 ≤ n by omega))
  have grid : (n-1)*(n+1) ≤ n^2 := by
    have e : n-1+1=n := by omega
    nlinarith
  rw [pow_succ]
  have four : 4 ≤ n^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left ((n^2)^n) four]

end AzizMackenzie.SubCoreMachine

