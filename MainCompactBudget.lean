import MainScheduleCost
import MainHeadroom

namespace AzizMackenzie.MainSchedule
open MainBounds ExtractionMarks

def compact (n : ℕ) := if n=1 then 1 else if n≤4 then 584 else max 584 ((batches n)^4)

theorem compact_upper (n : ℕ) : compact n ≤ max 584 ((batches n)^4) := by
  unfold compact; split
  · omega
  · split <;> omega

theorem compact_mono {a b} (positive : 0 < a) (le : a≤b) : compact a ≤ compact b := by
  by_cases one : a=1
  · rw [compact,if_pos one]; unfold compact
    split
    · omega
    · split <;> omega
  · have bn : b≠1 := by omega
    simp only [compact,if_neg one,if_neg bn]
    by_cases sa : a≤4
    · rw [if_pos sa]; split <;> omega
    · rw [if_neg sa,if_neg (by omega : ¬b≤4)]
      apply max_le_max_left
      apply Nat.pow_le_pow_left
      simpa [batches,snapshots,heightTower] using tower_mono positive le 5

private theorem linear_exp {a : ℕ} (h : 4≤a) : 4*a ≤ 2^a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => decide
  | succ k ih => rw [show 4+(k+1)=4+k+1 by omega,pow_succ]; omega

theorem compact_printed {n} (positive : 0 < n) : compact n ≤ queryBound n := by
  by_cases single : n=1
  · subst n; simp [compact,queryBound,batches,snapshots]
  · have two : 2≤n := by omega
    have base : 2 ≤ n^(n^n) := (show n≤n^(n^n) from by
      have pos : 0 < n^n := Nat.pow_pos positive
      simpa using (show n^1≤n^(n^n) from Nat.pow_le_pow_right positive (by omega))).trans' two
    have four : 4 ≤ snapshots n := (by decide : 4 ≤ 2^2).trans
      ((Nat.pow_le_pow_left two 2).trans (Nat.pow_le_pow_right positive base))
    have room : 4*snapshots n ≤ batches n := (linear_exp four).trans (Nat.pow_le_pow_left two _)
    apply (compact_upper n).trans
    apply max_le (base_queries two).le
    change (n^snapshots n)^4 ≤ n^batches n
    rw [←pow_mul,Nat.mul_comm (snapshots n)]
    exact Nat.pow_le_pow_right positive room

theorem predecessor_compact {n} (hn : 5≤n) : compact (n-1) ≤ batches n := by
  have k4 : 4 ≤ n-1 := by omega
  have kpos : 0 < n-1 := by omega
  have exps : (n-1)^((n-1)^(n-1)) < n^(n^n) := by
    simpa [heightTower] using tower_strict kpos (show n-1<n by omega) 2
  have room : 4*snapshots (n-1) ≤ snapshots n := by
    change 4*((n-1)^((n-1)^((n-1)^(n-1)))) ≤ n^(n^(n^n))
    calc
      _ ≤ n * n ^ ((n-1)^((n-1)^(n-1))) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = n ^ (((n-1)^((n-1)^(n-1)))+1) := by rw [pow_succ,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) exps
  have large := (local_coefficients hn).2
  have scalar := Nat.le_mul_of_pos_left (584+(bonusCount n+1)^2) (by omega : 0<2*(3*n+3))
  apply (compact_upper _).trans
  apply max_le (by omega)
  change ((n-1)^(snapshots (n-1)))^4 ≤ n^(snapshots n)
  rw [←pow_mul,Nat.mul_comm (snapshots (n-1))]
  exact (Nat.pow_le_pow_left (by omega : n-1≤n) _).trans (Nat.pow_le_pow_right (by omega) room)

/-- A single allocation frame reserves one extra check in each gap sweep
and a full gap budget on every restart. All arithmetic is integer-valued. -/
theorem compact_charge {n N M B Q q : ℕ} (m : M=N*n*(n-1)) (base : 16≤B)
    (sn : N≤B) (nn : n+1≤B) (qq : Q≤B) (child : q≤B)
    (mn : (M+1)*n≤B) (mm : (M+1)*M≤B) (mx : M+1≤B) :
    n + N*Q + (M+1)*iterationCost n N Q B + n*(2*B)*Q + (2*n*(n-1)+4)*q ≤ B^4 := by
  have cost : n + N*Q + (M+1)*iterationCost n N Q B + n*(2*B)*Q + (2*n*(n-1)+4)*q =
      n + N*Q + 2*((M+1)*n)*B*Q + ((M+1)*M)*(n+1) + 2*((M+1)*M)*B*Q +
      (M+1)*Q + 2*n*B*Q + 2*n*(n-1)*q + 4*q := by
    unfold iterationCost gapLimit; rw [←m]; ring
  rw [cost]
  calc
    _ ≤ B+B*B+2*B*B*B+B*B+2*B*B*B+B*B+2*B*B*B+2*B*B*B+4*B := by gcongr <;> omega
    _ = 8*B^3 + 3*B^2 + 5*B := by ring
    _ ≤ 16*B^3 := by
      have sq : B^2 ≤ B^3 := Nat.pow_le_pow_right (by omega) (by decide)
      have one : B^1 ≤ B^3 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [pow_one] at one; omega
    _ ≤ B^4 := by rw [pow_succ B 3,mul_comm (B^3)]; exact Nat.mul_le_mul_right _ base

theorem level_charge {n} (h : 5≤n) :
    let B := batches n
    let M := bonusCount n
    let N := snapshots n
    let Q := (n^2)^(n+1)
    n + N*Q + (M+1)*iterationCost n N Q B + n*(2*B)*Q + (2*n*(n-1)+4)*compact (n-1) ≤ B^4 := by
  intro B M N Q
  have coef := (local_coefficients h).2
  have a := Nat.le_mul_of_pos_left (584+(M+1)^2) (by omega : 0<2*(3*n+3))
  have b := Nat.le_mul_of_pos_right (2*(3*n+3)) (by omega : 0<584+(M+1)^2)
  change 2*(2*(3*n+3)*(584+(M+1)^2))<B at coef
  have square : (M+1)^2≤B := by omega
  have pos : 0<N := Nat.pow_pos (by omega)
  have mn : n≤M := (Nat.le_mul_of_pos_left _ pos).trans (Nat.le_mul_of_pos_right (N*n) (by omega : 0 < n-1))
  have sn : N≤M := (Nat.le_mul_of_pos_right N (by omega : 0 < n)).trans (Nat.le_mul_of_pos_right (N*n) (by omega : 0 < n-1))
  have mB : M+1≤B := by nlinarith [Nat.zero_le (M*M)]
  have mm : (M+1)*M ≤ B := (Nat.mul_le_mul_left (M+1) (by omega : M≤M+1)).trans (by simpa [sq] using square)
  exact compact_charge rfl (by omega) (by omega) (by omega)
    ((Nat.pow_le_pow_left (by omega : n^2 ≤ 2*n^2) (n+1)).trans (nodes_le h))
    (predecessor_compact h) ((Nat.mul_le_mul_left _ mn).trans mm) mm mB

theorem gob_compact {n : ℕ} (h : 5≤n) :
    (2*n*(n-1))*compact (n-1) ≤ queryBound (n-1) := by
  let k := n-1
  have hk : 4≤k := by dsimp [k]; omega
  have eq : n=k+1 := by dsimp [k]; omega
  have height : compact k ≤ max (10^4) ((batches k)^4) := by
    exact (compact_upper _).trans (max_le_max_right _ (by decide))
  have factor : 2*(k+1)*k ≤ (k+1)*k*(k+2) := by
    rw [show 2*(k+1)*k = (k+1)*k*2 by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  change 2*n*k*compact k ≤ queryBound k
  rw [eq]; exact (Nat.mul_le_mul factor height).trans (goLeft_subcalls_bound hk)

end AzizMackenzie.MainSchedule