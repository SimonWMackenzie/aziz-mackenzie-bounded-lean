import OperationalSweep
import OperationalConnected
import OperationalTrace
import SubCoreContinuation
import WitnessComplete

namespace AzizMackenzie.OperationalCost
open Target SubCoreMachine ConnectedCuts MainSchedule WitnessPopulation WitnessCost

theorem square_le_twice {n F} (four : 4≤n) (bound : Standalone n F) : n^2≤2*F := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨q,a,r⟩ := program_runs m
  have cost := charged r _ (pays_opening (m:=m) (by omega))
  have valid (i) : Physical.TableValid (PhysicalTarget.profileVal (profile m)) (tables m i) := by
    intro c hc
    change c∈[cells i] at hc
    simpa only [List.mem_singleton.mp hc] using WitnessPopulation.measured i
  have order (i) : IntervalLists.Ordered ((tables m i).map Physical.Cell.ends) := by
    change List.Pairwise _ [_]
    simp
  have actual := (actual_iff _ _).mpr bound
  have upper : q≤0+F := actual (profile m) (cutter m) (tables m) valid order
    ⟨(supplied m).separate,width m,(supplied m).equal⟩ 0 _ _ q a r
  nlinarith

/-- The least possible bound over all one-call, stop-at-return transcripts.
It is finite because the physical SubCore has a uniform certified allowance. -/
noncomputable def worst (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ F, Standalone n F from
    ⟨ConnectedCuts.subCost n,(actual_iff _ _).mp (allowance n)⟩)

theorem worst_spec (n : ℕ) : Standalone n (worst n) := by
  classical
  exact Nat.find_spec _
theorem worst_le (n F : ℕ) (h : Standalone n F) : worst n≤F := by
  classical
  exact Nat.find_min' _ h

theorem proportional_relative {n F} (p : Profile n) (four : 4≤n) (bound : Standalone n F) :
    (∃ q a, Runs p (sweep (show 2≤n by omega) F) q a) ∧
    ∀ q a, Runs p (sweep (show 2≤n by omega) F) q a →
      q≤n*(F+n^2) ∧ q≤3*n*F ∧ ProportionalPart p Target.cake a := by
  obtain ⟨run,ok⟩ := sweep_charge p (by omega) ((actual_iff _ _).mpr bound)
  refine ⟨run,fun q a r => ?_⟩
  obtain ⟨paid,good⟩ := ok q a r
  exact ⟨paid,by nlinarith [Nat.mul_le_mul_left n (square_le_twice four bound)],good⟩

theorem connected_relative {n F} (p : Profile n) (four : 4≤n) (bound : Standalone n F) :
    (∃ q a, Runs p (connected n F) q a) ∧ ∀ q a, Runs p (connected n F) q a →
      q≤n*(F+n*n+3*n*(n+1)+1) ∧ q≤13*n*F ∧ PartialResult p a := by
  obtain ⟨run,ok⟩ := connected_charge p (by omega) ((actual_iff _ _).mpr bound)
  refine ⟨run,fun q a r => ?_⟩
  obtain ⟨paid,good⟩ := ok q a r
  have extra : n*n+3*n*(n+1)+1≤6*n^2 := by nlinarith
  have fit : F+n*n+3*n*(n+1)+1≤13*F := by nlinarith [square_le_twice four bound]
  exact ⟨paid,by nlinarith [Nat.mul_le_mul_left n fit],good⟩

#print axioms actual_iff
#print axioms square_le_twice
#print axioms proportional_relative
#print axioms connected_relative
end AzizMackenzie.OperationalCost
