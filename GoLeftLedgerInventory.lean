import GoLeftCommit
import GoLeftFreeState
namespace AzizMackenzie.GoLeftPhysical
open GoLeftControl Target Physical SuffixCut ExtractionMarks Set MeasureTheory
variable {n : ℕ} {J : Type*} [DecidableEq J] {s : Snapshots J (Fin n) ℝ}

namespace Turn
variable {d : Fin n → ℕ} {data : Ledger J n} (turn : Turn s (data.view d)) (t : Tables J n)
    (p : Profile n) (corr : Corresponds t s p) (sep : SeparatedRows s) (outside : BankOutside s (data.view d))
    (al : Allocation (d turn.label+1))
    (div : Main.Division (pool (turn.exactPlan p.μ).secondSet
      (fun j => s.strip j turn.label (d turn.label))) (fun i => piece (al i)))
    (ef : Main.EnvyFree (fun a => p.μ (turn.players a)) (fun a => piece (al a)))

local instance (i : Fin n) : IsFiniteMeasure (p.μ i) := p.finite i

include corr in
theorem commit_refund :
    area (turn.commit t al).unassigned = area data.unassigned ∪
      (turn.move p.μ sep outside (fun i => piece (al i)) div ef).refund := by
  let m := turn.move p.μ sep outside (fun i => piece (al i)) div ef
  have comp := turn.plan_from_cache p.μ _ _ (t.left_correct corr (data.view d) turn.label)
    (t.new_correct corr (data.view d) turn.label)
  obtain ⟨one,two,_⟩ := comp
  change (turn.plan (t.leftWeight d turn.label) (t.newWeight d turn.label)).firstSet = _ at one
  change (turn.plan (t.leftWeight d turn.label) (t.newWeight d turn.label)).secondSet = _ at two
  change area (data.unassigned ++ _) = area data.unassigned ∪ m.refund
  rw [Tables.area_append]
  congr 1
  ext z
  simp only [Tables.area_flatMap,Finset.mem_toList,List.mem_finRange,true_and,
    PhysicalMove.refund,mem_pool,mem_iUnion]
  change (∃ j ∈ (turn.cachePlan t).firstSet ∪ (turn.cachePlan t).secondSet,
    ∃ k, z ∈ area (t.scraps turn.o d turn.round.after (turn.cachePlan t).secondSet (some turn.label) j k)) ↔ _
  have rowsEq : (turn.cachePlan t).firstSet ∪ (turn.cachePlan t).secondSet = m.removedRows := by
    change _ = ((turn.exactPlan p.μ).population _).firstSet ∪ ((turn.exactPlan p.μ).population _).secondSet
    simp only [cachePlan,one,two,RoundPlan.population_first,RoundPlan.population_second]
  have cells (j : J) (k : Fin n) : area (t.scraps turn.o d turn.round.after (turn.cachePlan t).secondSet (some turn.label) j k) = m.givenBack j k := by
    rw [t.scraps_geometry corr turn.o rfl]
    change _ = s.returned j k (s.rank k (turn.round.after k)) \ (if j ∈ ((turn.exactPlan p.μ).population _).secondSet ∧ k = turn.label then s.strip j turn.label (d turn.label) else ∅)
    by_cases eq : k = turn.label
    · subst k; simp [cachePlan,two]
    · simp [cachePlan,two,eq,Ne.symm eq]
  simp only [cells,rowsEq]

include corr sep outside div ef in
theorem commit_inventory {U : Set ℝ} (inv : Inventory s U (area data.unassigned) (data.view d)) :
    Inventory s U (area (turn.commit t al).unassigned) ((turn.commit t al).view (advance d turn.label)) := by
  let m := turn.move p.μ sep outside (fun i => piece (al i)) div ef
  rw [turn.commit_model t p corr sep outside al div ef,turn.commit_refund t p corr sep outside al div ef]
  exact m.next_inventory sep outside inv (fun r => turn.member_position r)

end Turn
end AzizMackenzie.GoLeftPhysical

