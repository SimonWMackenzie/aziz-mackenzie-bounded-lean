import FourPhases
import FourEndValues
import CutterGrid

/-! The three actual endgame decision trees on a measured residue. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace AzizMackenzie.FourFinal
open Target FourPhase FourPhases FourStage FourTerminalGrid FourEndValues FourFinishChoice FourLedger
abbrev A := Fin 4
abbrev Table := FourMarks.Table

private def pad {k} (p : Program 4 k) : (m : ℕ) → Program 4 (k+m)
  | 0 => p
  | m+1 => CutterGrid.pad (pad p m)
private theorem pad_ok {k} (P : Profile 4) (p : Program 4 k) (h : Verified P p) (s : ℕ) :
    Verified P (pad p s) := by
  induction s with
  | zero => exact h
  | succ m ih => exact CutterGrid.pad_ok P _ ih

noncomputable def share (rule : FourFinishChoice.Rule) (p : Equiv.Perm A) (ls : List Table) :=
  give ls (p.symm.trans (select rule p ls))

theorem complete {P : Profile 4} {src old left} (s : State P src old left Finset.univ)
    (p : Equiv.Perm A) (rule : FourFinishChoice.Rule) (ls : List Table) (len : ls.length = counts rule)
    (t : ℝ) (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (cutter p rule) t left ls)
    (allowed : permits (fun i j => Dom old left (p i) (p j)) rule) :
    Stage P src (append old (share rule p ls)) [] ∧ Fair (append old (share rule p ls)) := by
  let b := share rule p ls
  have small : ls.length ≤ 4 := by rw [len]; cases rule <;> decide
  have part := award P left ls _ _ chain s.stage.ordered small (p.symm.trans (select rule p ls))
  have pref := safe P _ rule p _ _ len _ chain s.stage.ordered allowed
  refine ⟨s.stage.compose part,?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := p.surjective i
  obtain ⟨j,rfl⟩ := p.surjective j
  rw [raw_append,raw_append]
  rcases pref i j with dom|enough
  · have used := part.charge s.stage.ordered s.stage.validLeft (p i) (p j)
    change raw b (p i) (p j) + 0 ≤ _ at used
    have own := nonnegative part (p i) (p i)
    change 0 ≤ raw b (p i) (p i) at own
    change raw old _ _ + _ ≤ raw old _ _ at dom
    change raw old _ _ + raw b _ _ ≤ raw old _ _ + raw b _ _
    linarith
  · apply add_le_add (s.fair _ _)
    simpa [raw,share,give,blocks] using enough

noncomputable def after {k : ℕ} (rule : FourFinishChoice.Rule) (p : Equiv.Perm A) (old : A → Table)
    (next : (A → Table) → Program 4 k) (ls : List Table) :=
  next (append old (share rule p ls))

noncomputable def play {k : ℕ} (rule : FourFinishChoice.Rule) (p : Equiv.Perm A) (old : A → Table)
    (left : Table) (next : (A → Table) → Program 4 k) : Program 4 (k+15) :=
  match rule with
  | .one => pad (ResidueGrid.equalParts (p 3) 0 left (after .one p old next)) 15
  | .pair => pad (ResidueGrid.equalParts (p 2) 1 left (after .pair p old next)) 10
  | .ordered => ResidueGrid.equalParts (p 3) 3 left (after .ordered p old next)

theorem play_ok {k : ℕ} (P : Profile 4) (src : Table) (p : Equiv.Perm A) (old : A → Table)
    (left : Table) (s : State P src old left Finset.univ) (rule : FourFinishChoice.Rule)
    (allowed : permits (fun i j => Dom old left (p i) (p j)) rule)
    (next : (A → Table) → Program 4 k)
    (post : ∀ a, Stage P src a [] → Fair a → Verified P (next a)) :
    Verified P (play rule p old left next) := by
  have finish (ls : List Table) (len : ls.length = counts rule) (t : ℝ)
      (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (cutter p rule) t left ls) :
      Verified P (after rule p old next ls) := by
    obtain ⟨part,ef⟩ := complete s p rule ls len t chain allowed
    exact post _ part ef
  cases rule with
  | one =>
    apply pad_ok
    exact ResidueGrid.equalParts_ok P (p 3) 0 left s.stage.validLeft _ (fun l n h => finish l n _ h)
  | pair =>
    apply pad_ok
    exact ResidueGrid.equalParts_ok P (p 2) 1 left s.stage.validLeft _ (fun l n h => finish l n _ h)
  | ordered =>
    exact ResidueGrid.equalParts_ok P (p 3) 3 left s.stage.validLeft _ (fun l n h => finish l n _ h)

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

end AzizMackenzie.FourFinal





