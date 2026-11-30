import CorePhysicalResult
import CoreQueryCeiling

namespace AzizMackenzie.SubCoreMachine
open Target Records Physical PhysicalTarget SuffixCut IntervalLists CoreGridGeometry
variable {n b : ℕ}

private theorem base_depth (v : Profile n) (t : Id n → Table n) : MeetsCall v t (run 1) 2 := by
  intro w f len fit da dl cfg feasible
  cases crew : f.agents with
  | nil =>
    have result : run 1 w f = .ok ⟨w,[]⟩ := by simp [run,crew,stages]
    rw [result]
    exact .ok (Progress.start cfg feasible)
  | cons a tail =>
    have rest : tail = [] := List.length_eq_zero_iff.mp (by simp only [crew,List.length_cons] at len; omega)
    have single : f.agents = [a] := by simpa [rest] using crew
    have room : f.labels ≠ [] := by intro empty; simp [single,empty] at fit
    obtain ⟨k,hk,result,good⟩ := singleton_return 0 v t w f cfg a single
      (feasible.affordable cfg room (by simp [single]))
    rw [result]
    apply Safe.ok
    exact ⟨cfg,Changes.refl _ _,feasible,good,by simp [Represents,rest],fun _ => ⟨_,List.mem_cons_self,rfl⟩⟩

/-- Depth m suffices for any m-participant SubCore call. -/
theorem tight_depth (v : Profile n) (t : Id n → Table n) (d : ℕ) :
    MeetsCall v t (run (d+1)) (d+2) := by
  induction d with
  | zero => exact base_depth v t
  | succ d ih =>
    intro w f lt fit da dl cfg fe
    exact stages_safe w f (run (d+1)) ih cfg fe da dl fit (by omega) f.agents [] rfl
      ⟨w,[]⟩ (Progress.start cfg fe)

noncomputable def boundedCore (n : ℕ) (two : 2 ≤ n) (cutter : Id n) (input : Table n)
    (error : Failure → Program n b) (next : PhysicalReply n → Program n b) : Program n (b+(n^2)^(n+1)) :=
  let tree := ResidueGrid.equalParts cutter (n-1) input fun ls =>
    let t := labels ls
    let callback := fun r => match decode cutter t r with
      | none => error .noFreeLabel
      | some out => next out
    compile t error callback (passes n (n-1)) (run (n-1) ⟨0,RootMeasured.initial t⟩ (rootRequest cutter))
  spare (by rw [ResidueGrid.height_eq]; have := physical_query_ceiling n two; omega) tree

theorem boundedCore_ok (v : Profile n) (two : 2 ≤ n) (cutter : Id n) (input : Table n)
    (valid : TableValid (profileVal v) input) (ordered : Ordered (input.map Cell.ends))
    (error : Failure → Program n b) (next : PhysicalReply n → Program n b)
    (post : ∀ out, CertifiedCore v cutter input out → Verified v (next out)) :
    Verified v (boundedCore n two cutter input error next) := by
  unfold boundedCore
  apply spare_ok
  apply ResidueGrid.equalParts_ok v cutter (n-1) input valid
  intro ls len chain
  have size : n-1+1 = n := by omega
  have denom : ((n-1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast size
  rw [denom] at chain
  let t := labels ls
  have grid := of_chain v cutter (len.trans size) chain ordered
  let f := rootRequest cutter
  have ncrew : f.agents.length < (List.finRange n).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨cutter,by simp,by simp⟩
  have limit : f.agents.length < n := by simpa using ncrew
  have labs : f.labels.length = n := by simp [f,rootRequest]
  have depth : n-2+1 = n-1 := by omega
  let w : World n := ⟨0,RootMeasured.initial t⟩
  have execution := tight_depth v t (n-2) w f (by omega) (by omega) ((List.nodup_finRange n).filter _)
    (List.nodup_finRange n) (initial_configuration v cutter t grid.valid grid.ordered) (root_feasible w cutter)
  rw [depth] at execution
  apply compile_ok v t grid.valid grid.ordered error _ _ (run_bounded _ _ _ (root_small cutter)) execution
  intro r p
  obtain ⟨out,found,h⟩ := decode_ok v two cutter input t grid r p
  change Verified v (match decode cutter t r with | none => error .noFreeLabel | some x => next x)
  rw [found]
  exact post _ h

end AzizMackenzie.SubCoreMachine

