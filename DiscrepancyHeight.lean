import MainControl
import MainCoreChecked
namespace AzizMackenzie.MainSchedule
open Target ExtractionMarks

/-- The initial sweep and the while loop use at most 2nB actual Core
calls altogether. Every Core operates on its input's measured table. -/
theorem discrepancy_queries {n} (hn : 2≤n) (B b : ℕ) :
    disputeHeight n ((n^2)^(n+1)) B b ≤ b+B*n*(n^3*(n^2)^n) := by
  rw [disputeHeight,height_eq,height_eq,pow_succ (n^2) n]
  have factor : 2*(B*n*(n^2)^n*n^2) ≤ n*(B*n*(n^2)^n*n^2) := Nat.mul_le_mul_right _ hn
  nlinarith only [factor]

end AzizMackenzie.MainSchedule
