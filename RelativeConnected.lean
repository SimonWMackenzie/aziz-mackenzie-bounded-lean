import RelativeCosts
import ConnectedProtocol

/-! Relative cost for the actual ConnectedPieces tree. Removing the
unused allowance at its root does not change any execution. -/
namespace AzizMackenzie.RelativeCosts
open Target ConnectedCuts ConnectedProtocol SubCoreMachine

theorem connected_runs {n} (P : Profile n) (two : 2≤n) {q a}
    (r : Runs P (ConnectedProtocol.program n) q a) :
    q ≤ connectedCost n ∧ PartialResult P a := by
  obtain ⟨_,post⟩ := ConnectedProtocol.connected_pieces P
  have raw : Runs P (CompileTrim.readVector start finish n id forTotals) q a := by
    unfold ConnectedProtocol.program at r
    rw [dif_pos two] at r
    exact (runs_spare P _ _ q a).mp r
  exact ⟨by simpa [connectedCost] using height_of_run raw,(post q a r).2⟩

theorem connected_relative {n} (P : Profile n) (two : 2≤n) (F : ℕ)
    (budget : subCost n ≤ F) {q a} (r : Runs P (ConnectedProtocol.program n) q a) :
    q ≤ 7*n*F ∧ PartialResult P a :=
  ⟨(connected_runs P two r).1.trans (relative n F two budget).1,(connected_runs P two r).2⟩

#print axioms connected_relative
end AzizMackenzie.RelativeCosts
