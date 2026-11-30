import MainControl
import MainBounds

namespace AzizMackenzie.MainSchedule
open MainBounds ExtractionMarks

def iterationCost (n N c B : ℕ) :=
  2*n*B*c + (N*n*(n-1))*(n+1) + (gapLimit N n B)*c

theorem iteration_height (n N c B b : ℕ) :
    iterationHeight n N c B b = b+iterationCost n N c B := by
  simp only [iterationHeight,passHeight,disputeHeight,passBudget_eq,height_eq,iterationCost]
  ring

theorem prepare_height (n N c B b fuel : ℕ) :
    prepareHeight n N c B b fuel = b + fuel*iterationCost n N c B := by
  induction fuel with
  | zero => simp [prepareHeight]
  | succ fuel ih => rw [prepareHeight,iteration_height,ih]; ring

theorem schedule_height (n N c B b : ℕ) :
    height c (prepareHeight n N c B b (N*n*(n-1)+1)) N =
      b + (N*c+(N*n*(n-1)+1)*iterationCost n N c B) := by
  rw [prepare_height,height_eq]; ring

theorem printed_height {n} (hn : 5≤n) (b : ℕ) :
    height ((n^2)^(n+1))
      (prepareHeight n (snapshots n) ((n^2)^(n+1)) (batches n) b (bonusCount n + 1)) (snapshots n) ≤
      b + (batches n)^5 := by
  let B := batches n
  let N := snapshots n
  let M := bonusCount n
  let Q := (n^2)^(n+1)
  have basic : 2*(2*((3*n+3)*(584+(M+1)^2))) < B := by
    simpa only [Nat.mul_assoc] using (local_coefficients hn).2
  have coef : 584+(M+1)^2 ≤ (3*n+3)*(584+(M+1)^2) := Nat.le_mul_of_pos_left _ (by omega)
  have ncoef : 3*n+3 ≤ (3*n+3)*(584+(M+1)^2) := Nat.le_mul_of_pos_right _ (by omega)
  have mB : M+1 ≤ B := by nlinarith [Nat.zero_le (M*M)]
  have nB : n+1≤B := by omega
  have b8 : 8 ≤ B := by omega
  have nN : N≤M := (Nat.le_mul_of_pos_right N (by omega : 0<n)).trans
    (Nat.le_mul_of_pos_right (N*n) (by omega : 0<n-1))
  have qB : Q≤B := (Nat.pow_le_pow_left (by omega : n^2 ≤ 2*n^2) (n+1)).trans (nodes_le hn)
  change height Q (prepareHeight n N Q B b (N*n*(n-1)+1)) N ≤ b+B^5
  rw [schedule_height]
  apply Nat.add_le_add_left
  have gap : gapLimit N n B ≤ 2*B^2+1 := by
    change M*(2*B)+1 ≤ 2*B^2+1
    exact Nat.add_le_add_right ((Nat.mul_le_mul_right (2*B) (by omega : M≤B)).trans_eq (by ring)) 1
  have spent : iterationCost n N Q B ≤ 2*B*B*B+B*B+(2*B^2+1)*B := by
    change 2*n*B*Q+M*(n+1)+gapLimit N n B*Q ≤ _
    gcongr <;> omega
  calc
    _ ≤ B*B+B*(2*B*B*B+B*B+(2*B^2+1)*B) := by change N*Q+(M+1)*_ ≤ _; gcongr; omega
    _ = 4*B^4+B^3+2*B^2 := by ring
    _ ≤ 7*B^4 := by
      have three : B^3 ≤ B^4 := Nat.pow_le_pow_right (by omega) (by decide)
      have two : B^2 ≤ B^4 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    _ ≤ B^5 := by rw [pow_succ B 4,mul_comm (B^4)]; exact Nat.mul_le_mul_right _ (by omega)

end AzizMackenzie.MainSchedule