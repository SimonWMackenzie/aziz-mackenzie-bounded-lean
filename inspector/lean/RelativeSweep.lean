import RelativeCore
import MainPrefixTree

namespace AzizMackenzie.QueryPost
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
generalize_query_rule AzizMackenzie.RelativeCosts.tightCore_ok across_project
end AzizMackenzie.QueryPost

namespace AzizMackenzie.RelativeCosts
open Target Physical ResidueLift ExtractionMarks MeasuredExits Main MainSchedule QueryPost Set MeasureTheory

private def proportional {n} (p : Profile n) : Terminal :=
  fun m a => ∀ h : m=n, ProportionalPart p Target.cake (h ▸ a)

/-- Read the whole cake once per agent, run one physical Core per
cutter, and return the accumulated holdings. -/
noncomputable def sweep {n : ℕ} (two : 2≤n) : Program n (MainSchedule.height (coreCost n) 0 n+n) :=
  readUnit fun xs => generate (tightCore n) (by omega) 0 (MainSchedule.start xs) n (fun _ s => .done s.cake)

theorem sweep_ok {n} (p : Profile n) (two : 2≤n) : Accepts (proportional p) p (sweep two) := by
  apply Rules.AzizMackenzie.MainSchedule.readUnit_ok (proportional p) p
  intro xs ch full
  apply Rules.AzizMackenzie.MainSchedule.generate_ok (proportional p) p _
    (Rules.AzizMackenzie.RelativeCosts.tightCore_ok (proportional p) p two) _ _ _ (start_ok p xs ch)
  intro base last path good
  change ∀ h : n=n, ProportionalPart p Target.cake (h ▸ last.cake)
  intro h
  obtain ⟨within,apart,fair,shares⟩ := prefix_prop p (by omega) ch path good
  rw [full] at within shares
  refine ⟨fun i => (within i).trans Ioc_subset_Icc_self,apart,fair,?_⟩
  intro i
  letI := p.atomless i
  change (p.μ i).real (Icc 0 1) / _ ≤ _
  simpa only [measureReal_congr Ioc_ae_eq_Icc] using shares i

theorem sweep_relative {n} (p : Profile n) (two : 2≤n) (F : ℕ) (budget : ConnectedCuts.subCost n ≤ F) :
    (∃ q a, Runs p (sweep two) q a) ∧ ∀ q a, Runs p (sweep two) q a →
      q ≤ prefixCost n ∧ q ≤ 2*n*F ∧ ProportionalPart p Target.cake a := by
  refine ⟨QueryPost.exists_run (sweep_ok p two),?_⟩
  intro q a r
  obtain ⟨b,good⟩ := QueryPost.runs r (sweep_ok p two)
  have paid : q ≤ prefixCost n := by simpa [prefixCost,MainSchedule.height_eq] using b
  exact ⟨paid,paid.trans (relative n F two budget).2,good rfl⟩

#print axioms sweep_relative
end AzizMackenzie.RelativeCosts


