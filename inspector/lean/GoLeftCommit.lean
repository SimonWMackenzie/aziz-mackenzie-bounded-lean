import GoLeftFreeze

namespace AzizMackenzie.GoLeftPhysical
open GoLeftControl Target Physical PhysicalTarget SuffixCut ExtractionMarks Set MeasureTheory
variable {n : ℕ} {J : Type*} [DecidableEq J]

def Ledger.view (data : Ledger J n) (d : Fin n → ℕ) : Holdings J (Fin n) ℝ :=
  ⟨data.live,d,fun i => piece (data.assigned i)⟩

theorem Holdings.agree {x y : Holdings J (Fin n) ℝ} (a : x.live=y.live) (b : x.depth=y.depth)
    (c : ∀ i, x.bank i=y.bank i) : x = y := by
  cases x; cases y
  congr <;> first | exact a | exact b | exact funext c

namespace Turn
variable {s : Snapshots J (Fin n) ℝ} {d : Fin n → ℕ} {data : Ledger J n}
    (turn : Turn s (data.view d)) (t : Tables J n)

noncomputable def cachePlan := turn.plan (t.leftWeight d turn.label) (t.newWeight d turn.label)

noncomputable def commit (al : Allocation (d turn.label+1)) : Ledger J n :=
  let apr := turn.cachePlan t
  t.freeze turn.o d turn.round.after data apr.stageTwo.keep (apr.firstSet ∪ apr.secondSet)
    apr.secondSet (some turn.label) (fun i => Tables.payout al (position turn.o turn.label i))

theorem commit_size (al : Allocation (d turn.label+1)) :
    (turn.commit t al).live.card = GoLeft.stock (unused (advance d turn.label)) := turn.checked_size _ _

variable (p : Profile n) (corr : Corresponds t s p) (rows : SeparatedRows s)
    (old : BankOutside s (data.view d)) (al : Allocation (d turn.label+1))
    (div : Main.Division (pool (turn.exactPlan p.μ).secondSet
      (fun j => s.strip j turn.label (d turn.label))) (fun i => piece (al i)))
    (ef : Main.EnvyFree (fun a => p.μ (turn.players a)) (fun a => piece (al a)))

include corr in
theorem commit_model : letI : ∀ i, IsFiniteMeasure (p.μ i) := p.finite
    (turn.commit t al).view (advance d turn.label) =
      (turn.move p.μ rows old (fun i => piece (al i)) div ef).finish := by
  letI : ∀ i, IsFiniteMeasure (p.μ i) := p.finite
  let m := turn.move p.μ rows old (fun i => piece (al i)) div ef
  have checked := turn.plan_from_cache p.μ _ _ (t.left_correct corr (data.view d) turn.label)
    (t.new_correct corr (data.view d) turn.label)
  obtain ⟨first,second,survive⟩ := checked
  change (turn.plan (t.leftWeight d turn.label) (t.newWeight d turn.label)).firstSet = _ at first
  change (turn.plan (t.leftWeight d turn.label) (t.newWeight d turn.label)).secondSet = _ at second
  apply Holdings.agree
  · change (turn.cachePlan t).stageTwo.keep = ((turn.exactPlan p.μ).population (Fintype.card_fin n).symm).stageTwo.keep
    have keep {a b : ℕ} {pool : Finset J} {first second : List (Fin n)} {w v : Fin n → J → ℝ} {l : ℕ} (pl : RoundPlan pool first second w v a l) (eq : a = b) : (pl.population eq).stageTwo.keep = pl.stageTwo.keep := by subst b; rfl
    rw [keep]; exact survive
  · rfl
  · intro i
    change piece ((turn.commit t al).assigned i) = _
    rw [commit,t.freeze_bank corr turn.o rfl]
    change afterDeposit ((turn.cachePlan t).firstSet ∪ (turn.cachePlan t).secondSet) _ _ _ = afterDeposit (((turn.exactPlan p.μ).population (Fintype.card_fin n).symm).firstSet ∪ ((turn.exactPlan p.μ).population (Fintype.card_fin n).symm).secondSet) _ _ _
    simp only [cachePlan,RoundPlan.population_first,RoundPlan.population_second]
    rw [Tables.payout_geometry,turn.rank_agrees,first,second]
    rfl

end Turn
end AzizMackenzie.GoLeftPhysical



