import FourCheapGrid
import FourFinal

/-! The final three historical cases use zero, four, or twelve
additional queries, recording only the other three agents at a cut. -/
namespace AzizMackenzie.FourCompactFinish
open Target FourPhase FourPhases FourStage FourEndValues FourFinishChoice
abbrev A := Fin 4
abbrev Table := FourMarks.Table

noncomputable def play {k} (rule : FourFinishChoice.Rule) (p : Equiv.Perm A) (old : A → Table)
    (left : Table) (next : (A → Table) → Program 4 k) : Program 4 (k+12) :=
  match rule with
  | .one => CompileTrim.liftBy 12 (FourCheapGrid.equalParts (p 3) 0 left (FourFinal.after .one p old next)) |> fun t =>
    cast (congrArg (Program 4) (Nat.add_comm 12 k)) t
  | .pair => CompileTrim.liftBy 8 (FourCheapGrid.equalParts (p 2) 1 left (FourFinal.after .pair p old next)) |> fun t =>
    cast (congrArg (Program 4) (show 8 + (k+4) = k+12 by omega)) t
  | .ordered => FourCheapGrid.equalParts (p 3) 3 left (FourFinal.after .ordered p old next)

private theorem move {k l} (P : Profile 4) (e : k=l) (t : Program 4 k) (h : Verified P t) :
    Verified P (cast (congrArg (Program 4) e) t) := by cases e; exact h

theorem play_ok {k} (P : Profile 4) (src : Table) (p : Equiv.Perm A) (old : A → Table)
    (left : Table) (s : State P src old left Finset.univ) (rule : FourFinishChoice.Rule)
    (allowed : permits (fun i j => Dom old left (p i) (p j)) rule)
    (next : (A → Table) → Program 4 k)
    (post : ∀ a, Stage P src a [] → Fair a → Verified P (next a)) :
    Verified P (play rule p old left next) := by
  have finish (ls : List Table) (len : ls.length = counts rule) (t : ℝ)
      (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (cutter p rule) t left ls) :
      Verified P (FourFinal.after rule p old next ls) := by
    obtain ⟨part,ef⟩ := FourFinal.complete s p rule ls len t chain allowed
    exact post _ part ef
  cases rule with
  | one =>
    refine move P (Nat.add_comm 12 k) _ (CompileTrim.liftBy_ok P 12 _ ?_)
    exact FourCheapGrid.equalParts_ok P (p 3) 0 left s.stage.validLeft _ (fun l n h => finish l n _ h)
  | pair =>
    refine move P (show 8+(k+4)=k+12 by omega) _ (CompileTrim.liftBy_ok P 8 _ ?_)
    exact FourCheapGrid.equalParts_ok P (p 2) 1 left s.stage.validLeft _ (fun l n h => finish l n _ h)
  | ordered =>
    exact FourCheapGrid.equalParts_ok P (p 3) 3 left s.stage.validLeft _ (fun l n h => finish l n _ h)

noncomputable def run {k} (old : A → Table) (left : Table) (next : (A → Table) → Program 4 k) :=
  let q := FourFinishChoice.choose (Dom old left)
  play q.2 (roles q.1) old left next

theorem run_ok {k} (P : Profile 4) (src : Table) (old : A → Table) (left : Table)
    (s : State P src old left Finset.univ) (next : (A → Table) → Program 4 k)
    (post : ∀ a, Stage P src a [] → Fair a → Verified P (next a)) : Verified P (run old left next) := by
  classical
  let q := FourFinishChoice.choose (Dom old left)
  have observable : FourFinishChoice.Allowed (Dom old left) q := FourFinishChoice.choose_ok (Dom old left)
    (fun i => cardinal old left (fun j => s.doneAt _ (Finset.mem_univ j)) i)
  obtain ⟨distinct,legal⟩ := observable
  have good : permits (fun i j => Dom old left (FourScan.asFun q.1 i) (FourScan.asFun q.1 j)) q.2 := by
    cases eq : q.2 <;> simpa only [eq,permits] using legal
  have permitted : permits (fun i j => Dom old left (roles q.1 i) (roles q.1 j)) q.2 := by
    simpa only [roles_ok q.1 distinct] using good
  exact play_ok P src (roles q.1) old left s q.2 permitted next post
end AzizMackenzie.FourCompactFinish

