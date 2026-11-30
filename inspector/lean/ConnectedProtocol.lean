import ConnectedScale
import ConnectedBudget
import ConnectedPost

namespace AzizMackenzie.QueryPost
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
generalize_query_rule AzizMackenzie.ConnectedCuts.visit_ok
generalize_query_rule AzizMackenzie.CompileTrim.readVector_ok across_project
generalize_query_rule AzizMackenzie.SubCoreMachine.spare_ok including CompileTrim, SubCoreProgram
end AzizMackenzie.QueryPost

namespace AzizMackenzie.ConnectedProtocol
open Target Physical PhysicalTarget ConnectedCuts ConnectedLengths QueryPost Set MeasureTheory
variable {n : ℕ}

noncomputable def forTotals (totals : Fin n → ℝ) : Program n (visitsCost n 0 (List.finRange n).length) :=
  simulate (flags totals) (visit (threshold totals) (fun s => .done (physicalOutput s)) (List.finRange n) (fun _ => none))

private def terminal (p : Profile n) : Terminal := fun m result => ∀ h : m=n, PartialResult p (h ▸ result)

theorem forTotals_ok (p : Profile n) (two : 2 ≤ n) (totals : Fin n → ℝ)
    (measured : ∀ i, totals i = (p.μ i).real Target.cake) : Accepts (terminal p) p (forTotals totals) := by
  let v := mixed p (flags totals)
  obtain ⟨pos,total,cash⟩ := effective p two totals measured
  apply simulate_ok
  apply Rules.AzizMackenzie.ConnectedCuts.visit_ok (terminal p) v two (threshold totals) pos total
  · constructor <;> simp
  · intro s good all
    change ∀ h : n=n, PartialResult p (h ▸ physicalOutput s)
    intro h
    exact physical_of_effective totals measured (output_good good cash pos (fun j => all j (.inr (by simp))))

noncomputable def program (n : ℕ) : Program n (n*(n^2)^(n+1)) :=
  if two : 2≤n then
    SubCoreMachine.spare (by
      rw [List.length_finRange,visitsCost_eq,zero_add]
      have pay := Nat.mul_le_mul_left n (turn_ceiling n two)
      simpa [Nat.mul_add,Nat.add_comm] using pay)
      (CompileTrim.readVector Target.start Target.finish n id forTotals)
  else .done (fun _ => [.closed Target.start Target.finish])

private theorem single_ok (p : Profile n) (small : n<2) :
    PartialResult p (fun _ => [.closed Target.start Target.finish]) := by
  have region : Target.piece [.closed Target.start Target.finish] = Target.cake := by
    simp [Target.piece,Target.Cell.points,Target.cake,Target.start,Target.finish]
  have same (i j : Fin n) : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  constructor
  · intro i
    rw [region]
  · intro i
    rw [region]
    exact isPreconnected_Icc
  · intro i
    rw [region]
    exact ⟨0,by norm_num [Target.cake]⟩
  · intro i j diff
    exact (diff (same i j)).elim
  · intro i
    rw [region]
    have one : n=1 := by have := i.isLt; omega
    have denom : (3*(n:ℝ)) = 3 := by exact_mod_cast (show 3*n=3 by omega)
    rw [denom]
    have pos := measureReal_nonneg (μ:=p.μ i) (s:=Target.cake)
    linarith
  · intro i j
    exact le_rfl

theorem program_ok (p : Profile n) : Accepts (terminal p) p (program n) := by
  unfold program
  split
  · rename_i two
    apply Rules.AzizMackenzie.SubCoreMachine.spare_ok (terminal p)
    apply Rules.AzizMackenzie.CompileTrim.readVector_ok (terminal p) p _ _ (by norm_num [Target.start,Target.finish])
    exact forTotals_ok p two _ (fun _ => rfl)
  · rename_i small
    change ∀ h : n=n, PartialResult p (h ▸ _)
    exact fun _ => single_ok p (by omega)

/-- Every actual transcript of the single deterministic cake-cutting tree
uses at most the stated number of physical queries. Each returned share is
connected, physically disjoint from the others, and envy-free. -/
theorem connected_pieces (p : Profile n) :
    (∃ q a, Runs p (program n) q a) ∧
    ∀ q a, Runs p (program n) q a → q ≤ n*(n^2)^(n+1) ∧ PartialResult p a := by
  refine ⟨exists_run (program_ok p),?_⟩
  intro q a execution
  obtain ⟨cost,correct⟩ := QueryPost.runs execution (program_ok p)
  exact ⟨cost,correct rfl⟩

theorem each_share_isConnected {p : Profile n} {q a} (path : Runs p (program n) q a) (i : Fin n) :
    IsConnected (Target.piece (a i)) := by
  have h := ((connected_pieces p).2 q a path).2
  exact ⟨h.nonempty i,h.connected i⟩

end AzizMackenzie.ConnectedProtocol

