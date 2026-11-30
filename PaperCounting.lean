import MainCompactBudget
import AbsolutePartial

/-! Numerical checks for the manuscript's recursion-tree argument. -/
namespace AzizMackenzie.PaperCounting
open MainBounds SubCoreMachine ConnectedCuts RelativeCosts

/-- The initial whole-cake measurements fit when one extra query is charged
to each cutter in a sweep. -/
theorem core_with_startup {n : ℕ} (two : 2 ≤ n) :
    1 + coreCost n ≤ (n^2)^(n+1) := by
  apply le_trans _ (turn_ceiling n two)
  unfold coreCost turnCost drawCost
  have delta : (n-1)*(n+1) ≤ n*n := by
    have e : n-1+1=n := by omega
    nlinarith
  omega

#print axioms core_with_startup
end AzizMackenzie.PaperCounting
