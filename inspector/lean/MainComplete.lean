import MainFinalSweep
import MainScheduleProof
import MainScheduleCost
import MainUnit

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks MainBounds Set MeasureTheory ResidueLift Main

def branchHeight (n c B q g b : ℕ) := finishHeight n c B q b + g + 2*q

noncomputable def completeBranch {n N c q g b} (core : Core n c) (B : ℕ) (child : Lower n q)
    (go : SuccessHandler n N g) (base : Bases N n) (next : Allocation n → Program n b) :
    Branch n → Program n (branchHeight n c B q g b)
  | .exhausted => .done (fun _ => [])
  | .dominant x D =>
    embedBudget (by simp only [branchHeight,finishHeight]; omega)
      (dominantBranch D x.remaining x.cake (lowerTree child D.card) next)
  | .separated x E =>
    embedBudget (by simp only [branchHeight,finishHeight]; omega)
      (discrepantBranch E x.remaining x.cake
        (lowerTree child (highGroup E x.remaining).card) (lowerTree child ((highGroup E x.remaining)ᶜ).card) next)
  | .ready x fs tail =>
    embedBudget (by simp only [branchHeight]; omega)
      (go.run base x fs tail fun out => finalize core B child out next)

theorem completeBranch_ok {n N c q g b} (hn : 2≤n) (v : Profile n) (core : Core n c) (truth : Honest v core)
    (B : ℕ) (child : Lower n q) (sub : LowerCorrect child)
    (go : SuccessHandler n N g) (gok : go.Correct B (by omega))
    (input : Table n) (chk : MeasuredExits.Checked v input)
    {base : Bases N n} {sealed} (gen : Generated v (by omega) 0 (start input) N base sealed)
    (initial : Good v (area input) sealed) {result}
    (res : Acceptable v (area input) sealed base (fraction n B) result)
    (next : Allocation n → Program n b)
    (post : ∀ a, Division (area input) (holdings a) → EnvyFree v.μ (holdings a) → Verified v (next a)) :
    Verified v (completeBranch core B child go base next result) := by
  cases res with
  | @dominant x D gx archive pos short test =>
    simp only [completeBranch]
    apply embedBudget_ok _
    apply dominantBranch_ok v D _ gx.rest _ gx.division gx.apart gx.fair (gain x.toState)
      (fun i _ j _ => (state_margin v gx i j).le) test
      _ (lowerTree_ok sub (Finset.card_pos.mpr pos) short)
    intro a d fair
    exact post a (gx.cover ▸ d) fair
  | @separated x E archive e V gx held stop sizes =>
    obtain ⟨sep,apart,cov⟩ := held.parts x gx
    simp only [completeBranch]
    apply embedBudget_ok _
    apply discrepantBranch_ok (by omega) v E x.remaining e gx.rest stop x.cake gx.division gx.fair sep apart
      _ _ (lowerTree_ok sub sizes.1 sizes.2.1) (lowerTree_ok sub sizes.2.2.1 sizes.2.2.2)
    intro a d fair
    exact post a (cov ▸ d) fair
  | @ready x fs tail gx archive positive clear path =>
    simp only [completeBranch]
    apply embedBudget_ok _
    apply gok v input chk base sealed x fs tail gen initial gx archive positive clear path
    intro out cert
    exact finalize_ok hn v core truth B child sub out cert next post

def fullHeight (n q g : ℕ) :=
  let c := (n^2)^(n+1)
  let N := snapshots n
  let B := batches n
  height c (prepareHeight n N c B (branchHeight n c B q g 0) (bonusCount n+1)) N+n

noncomputable def large {n q g} (large : 5≤n) (child : Lower n q)
    (go : SuccessHandler n (snapshots n) g) : Program n (fullHeight n q g) :=
  readUnit fun input =>
    drive (protocolCore (by omega)) (by omega) (snapshots n) (batches n) input fun base result =>
      completeBranch (protocolCore (by omega)) (batches n) child go base
        (fun a => .done (k:=0) (withOrigin ⟨0,by omega⟩ a)) result

theorem large_ok {n q g} (hn : 5≤n) (child : Lower n q) (sub : LowerCorrect child)
    (go : SuccessHandler n (snapshots n) g) (gok : go.Correct (batches n) (by omega)) (v : Profile n) :
    Verified v (large hn child go) := by
  apply readUnit_ok
  intro xs chk areaEq
  apply drive_ok v hn xs chk
  intro base result sealed gen initial res
  apply completeBranch_ok (by omega) v _ (protocolCore_ok _ _) (batches n) child sub go gok xs chk gen initial res
  intro a d fair
  exact withOrigin_ok v _ _ (areaEq ▸ d) fair

end AzizMackenzie.MainSchedule