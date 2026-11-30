import ConnectedProtocol
import MainPrefix
namespace AzizMackenzie.QueryPost
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
generalize_query_rule AzizMackenzie.MainSchedule.generate_ok across_project
generalize_query_rule AzizMackenzie.MainSchedule.protocolCore_ok across_project
generalize_query_rule AzizMackenzie.MainSchedule.readUnit_ok across_project
end AzizMackenzie.QueryPost

namespace AzizMackenzie.MainSchedule
open Target Physical ResidueLift ExtractionMarks MeasuredExits Main QueryPost Set MeasureTheory

private def prefixTerminal {n} (p : Profile n) : Terminal :=
  fun m a => ∀ h : m=n, ProportionalPart p Target.cake (h ▸ a)

/-- Stop after each agent has cut once, and return the accumulated
allocation without distributing the remaining cake. -/
noncomputable def prefixTree (n : ℕ) : Program n (height ((n^2)^(n+1)) 0 n+n) :=
  if two : 2≤n then
    readUnit fun xs => generate (protocolCore two) (by omega) 0 (start xs) n (fun _ s => .done s.cake)
  else .done (fun _ => [.closed Target.start Target.finish])

theorem prefixTree_ok {n} (p : Profile n) : Accepts (prefixTerminal p) p (prefixTree n) := by
  unfold prefixTree
  split
  · rename_i two
    apply Rules.AzizMackenzie.MainSchedule.readUnit_ok (prefixTerminal p) p
    intro xs ch full
    apply Rules.AzizMackenzie.MainSchedule.generate_ok (prefixTerminal p) p _ (Rules.AzizMackenzie.MainSchedule.protocolCore_ok (prefixTerminal p) p two) _ _ _ (start_ok p xs ch)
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
  · rename_i small
    change ∀ h : n=n, ProportionalPart p Target.cake (h ▸ _)
    intro h
    have geom : piece [.closed Target.start Target.finish] = Target.cake := by
      simp [piece,Target.Cell.points,Target.cake,Target.start,Target.finish]
    refine ⟨fun _ => geom.le,fun i j ne => False.elim (ne (Fin.ext (by have := i.isLt; have := j.isLt; omega))),
      fun _ _ => le_rfl,?_⟩
    intro i
    have one : n=1 := by have := i.isLt; omega
    change _ ≤ (p.μ i).real (piece [.closed Target.start Target.finish])
    rw [geom]
    simp [one]

theorem partial_allocation {n} (v : Profile n) :
    (∃ q a, Runs v (prefixTree n) q a) ∧
    ∀ q a, Runs v (prefixTree n) q a → q ≤ n*(n^2)^(n+1)+n ∧ ProportionalPart v Target.cake a := by
  refine ⟨QueryPost.exists_run (prefixTree_ok v),?_⟩
  intro q a path
  obtain ⟨le,good⟩ := QueryPost.runs path (prefixTree_ok v)
  exact ⟨by simpa [height_eq] using le,good rfl⟩

#print axioms partial_allocation
end AzizMackenzie.MainSchedule
