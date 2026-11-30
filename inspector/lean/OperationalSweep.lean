import OperationalCost
import MainPrefixTree
namespace AzizMackenzie.OperationalCost
open Target Physical ResidueLift ExtractionMarks MeasuredExits Main MainSchedule QueryPost Set MeasureTheory
open SubCoreMachine CoreGridGeometry

noncomputable def scheduleCore (n F : ℕ) : MainSchedule.Core n (F+(n-1)*(n+1)) where
  ask {b} i xs next := spare (by rw [ResidueGrid.height_eq]; omega)
    (ResidueGrid.equalParts i (n-1) xs fun ls =>
      let t := labels ls
      let bad := fun (_ : Failure) => Program.done (fun _ => [])
      fitted F i t bad (fun r => match decode i t r with
        | none => bad .noFreeLabel
        | some z => next (extractAnswer z)))

theorem scheduleCore_ok (Q : Terminal) (p : Profile n) (two : 2≤n) {F} (lim : Actual n F) :
    Rules.AzizMackenzie.MainSchedule.Honest Q p (scheduleCore n F) := by
  intro b i xs ht next post
  have cost : ResidueGrid.height n (b+F) (n-1) ≤ b+(F+(n-1)*(n+1)) := by rw [ResidueGrid.height_eq]; omega
  apply Rules.AzizMackenzie.SubCoreMachine.spare_ok Q cost
  apply Rules.AzizMackenzie.ResidueGrid.equalParts_ok Q p i (n-1) xs ht.valid
  intro ls len chain
  have size : n-1+1=n := by omega
  have denom : ((n-1 : ℕ):ℝ)+1=n := by exact_mod_cast size
  rw [denom] at chain
  let t := labels ls
  have grid := of_chain p i (len.trans size) chain ht.ordered
  apply fitted_ok Q p two lim i t grid.valid grid.ordered ⟨grid.separate,_,grid.equal⟩
  intro r prog
  obtain ⟨out,found,cert⟩ := decode_ok p two i xs t grid r prog
  change Accepts Q p (match decode i t r with | none => Program.done (fun _ => []) | some z => next (extractAnswer z))
  rw [found]
  apply post
  apply local_of_partition p two i xs ht (extractAnswer out)
  · exact fun j => ⟨cert.distribution.valid j,cert.distribution.ordered j⟩
  · exact ⟨cert.distribution.wasteValid,cert.distribution.wasteOrdered⟩
  · exact cert.distribution.cover
  · exact cert.distribution.separate
  · exact cert.distribution.wasteSeparate
  · exact cert.envy
  · obtain ⟨_,_,_,j,_,_,ne,_,_,own,other⟩ := cert.complete
    exact ⟨j,ne,own,other⟩

private def proportional {n} (p : Profile n) : Terminal :=
  fun m a => ∀ h : m=n, ProportionalPart p Target.cake (h ▸ a)

/-- Read the whole cake once per agent, run one physical Core per
cutter, and return the accumulated holdings. -/
noncomputable def sweep {n : ℕ} (two : 2≤n) (F : ℕ) : Program n (MainSchedule.height ((F+(n-1)*(n+1))) 0 n+n) :=
  readUnit fun xs => generate (scheduleCore n F) (by omega) 0 (MainSchedule.start xs) n (fun _ s => .done s.cake)

theorem sweep_ok {n} (p : Profile n) (two : 2≤n) {F} (lim : Actual n F) : Accepts (proportional p) p (sweep two F) := by
  apply Rules.AzizMackenzie.MainSchedule.readUnit_ok (proportional p) p
  intro xs ch full
  apply Rules.AzizMackenzie.MainSchedule.generate_ok (proportional p) p _
    (scheduleCore_ok (proportional p) p two lim) _ _ _ (start_ok p xs ch)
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


theorem sweep_charge {n F} (p : Profile n) (two : 2≤n) (bound : Actual n F) :
    (∃ q a, Runs p (sweep two F) q a) ∧ ∀ q a, Runs p (sweep two F) q a →
      q≤n*(F+n^2) ∧ ProportionalPart p Target.cake a := by
  refine ⟨QueryPost.exists_run (sweep_ok p two bound),?_⟩
  intro q a r
  obtain ⟨used,good⟩ := QueryPost.runs r (sweep_ok p two bound)
  have e : n-1+1=n := by omega
  rw [MainSchedule.height_eq] at used
  exact ⟨by nlinarith,good rfl⟩

end AzizMackenzie.OperationalCost
