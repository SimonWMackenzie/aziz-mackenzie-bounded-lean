import RelativeSweep
import RelativeConnected

/-! Exact numerical bounds in the abstract, including the initial evaluations
of the entire cake. The decision trees are independent of the input profile. -/
namespace AzizMackenzie.AbsolutePartial
open Target MainSchedule ConnectedCuts RelativeCosts

def printed (n : ℕ) := n^3 * (n^2)^n

theorem printed_eq (n : ℕ) : n * (n^2)^(n+1) = printed n := by
  rw [pow_succ, printed]
  ring

private theorem sweep_fits {n : ℕ} (two : 2 ≤ n) :
    MainSchedule.height (RelativeCosts.coreCost n) 0 n + n ≤ printed n := by
  have amount : MainSchedule.height (RelativeCosts.coreCost n) 0 n + n = prefixCost n := by
    simp only [MainSchedule.height_eq, prefixCost, zero_add]
  rw [amount, prefix_exact n (by omega), ←printed_eq]
  apply Nat.mul_le_mul_left
  apply le_trans _ (turn_ceiling n two)
  unfold turnCost drawCost
  rw [pow_two]
  omega

/-- Removing the unused height allowance from Main's Core leaves exactly the
same runs with any fixed continuation, including their individual query counts. -/
theorem same_core {n b} (two : 2 ≤ n) (p : Profile n) (i : Fin n) (xs : SuffixCut.Table n)
    (next : MainSchedule.Answer n → Program n b) (q a) :
    Runs p ((protocolCore two).ask i xs next) q a ↔
      Runs p ((tightCore n).ask i xs next) q a := by
  simp only [protocolCore, SubCoreMachine.boundedCore, tightCore, runs_spare]
  rfl

/-- Use the first cutter sweep, with the one-agent case returning the cake. -/
noncomputable def firstSweep (n : ℕ) : Program n (printed n) :=
  if two : 2 ≤ n then SubCoreMachine.spare (sweep_fits two) (RelativeCosts.sweep two)
  else .done (fun _ => [.closed Target.start Target.finish])

private theorem done_run {n k q : ℕ} {p : Profile n} {x a : Allocation n}
    (r : Runs p (.done (k:=k) x) q a) : q=0 ∧ a=x := by
  cases r
  exact ⟨rfl,rfl⟩

theorem proportional (n : ℕ) (p : Profile n) :
    (∃ q a, Runs p (firstSweep n) q a) ∧
    ∀ q a, Runs p (firstSweep n) q a → q ≤ printed n ∧ ProportionalPart p cake a := by
  unfold firstSweep
  by_cases two : 2 ≤ n
  · simp only [dif_pos two]
    have verified := sweep_relative p two (subCost n) le_rfl
    constructor
    · obtain ⟨q,a,trace⟩ := verified.1
      exact ⟨q,a,(runs_spare p (sweep_fits two) (RelativeCosts.sweep two) q a).mpr trace⟩
    · intro q a trace
      have bare := (runs_spare p (sweep_fits two) (RelativeCosts.sweep two) q a).mp trace
      exact ⟨height_of_run trace, (verified.2 q a bare).2.2⟩
  · simp only [dif_neg two]
    refine ⟨⟨0,_,.done _⟩,?_⟩
    intro q a trace
    obtain ⟨rfl,rfl⟩ := done_run trace
    have r : Runs p (prefixTree n) 0 (fun _ => [.closed Target.start Target.finish]) := by
      rw [prefixTree, dif_neg two]
      exact .done _
    exact ⟨Nat.zero_le _,((partial_allocation p).2 _ _ r).2⟩

theorem connected (n : ℕ) (p : Profile n) :
    (∃ q a, Runs p (ConnectedProtocol.program n) q a) ∧
    ∀ q a, Runs p (ConnectedProtocol.program n) q a → q ≤ printed n ∧ PartialResult p a := by
  simpa only [printed_eq] using ConnectedProtocol.connected_pieces p

#print axioms proportional
#print axioms connected
end AzizMackenzie.AbsolutePartial

