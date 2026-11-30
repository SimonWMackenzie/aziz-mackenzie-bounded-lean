import GoLeftCommit
import GoLeftBank
namespace AzizMackenzie.GoLeftPhysical
open GoLeftControl Target Set MeasureTheory
variable {n : ℕ} {J : Type*} [DecidableEq J]
variable {s : Snapshots J (Fin n) ℝ} (p : Profile n)

noncomputable section
local instance (i : Fin n) : IsFiniteMeasure (p.μ i) := p.finite i

structure Accounted (measured : s.Measured p.μ) (x : Holdings J (Fin n) ℝ) : Prop where
  outside : BankOutside s x
  apart : Pairwise fun i a => Disjoint (x.bank i) (x.bank a)
  solvent : ∀ i a, ((s.table measured i a).account (x.account (p.μ i) i a)).reserve ≤
    (x.account (p.μ i) i a).frozenGap

def opening (rows : Finset J) (res : SuffixCut.Table n) : Ledger J n :=
  ⟨rows,fun _ => [],res⟩

theorem opening_accounted (measured : s.Measured p.μ) (rows : Finset J) (free : SuffixCut.Table n) :
    Accounted p measured ((opening rows free).view fun _ => 0) := by
  refine ⟨fun _ _ _ => empty_disjoint _,fun _ _ _ => empty_disjoint _,?_⟩
  intro i a
  have init := (s.table measured i a).initially_solvent rows
  simpa only [opening,Ledger.view,Holdings.account,piece,measureReal_empty,sub_self] using init

namespace Turn
variable {d : Fin n → ℕ} {old : Ledger J n}
    (turn : Turn s (old.view d)) (t : Tables J n) (measured : s.Measured p.μ)
    (corr : Corresponds t s p) (sep : SeparatedRows s) (inv : Accounted p measured (old.view d))
    (al : Allocation (d turn.label+1))
    (div : Main.Division (pool (turn.exactPlan p.μ).secondSet
      (fun j => s.strip j turn.label (d turn.label))) (fun i => piece (al i)))
    (ef : Main.EnvyFree (fun i => p.μ (turn.players i)) (fun i => piece (al i)))

include corr sep inv div ef in
theorem commit_accounted :
    Accounted p measured ((turn.commit t al).view (advance d turn.label)) := by
  let m := turn.move p.μ sep inv.outside (fun i => piece (al i)) div ef
  have step := turn.commit_model t p corr sep inv.outside al div ef
  change _ = m.finish at step
  rw [step]
  exact ⟨m.finish_outside sep inv.outside,m.finish_apart sep inv.outside inv.apart,
    fun i a => m.preserves_account measured i a (inv.solvent i a)⟩

end Turn
end
end AzizMackenzie.GoLeftPhysical

