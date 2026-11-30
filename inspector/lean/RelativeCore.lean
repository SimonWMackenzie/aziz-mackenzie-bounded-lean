import RelativeCosts
import MainCoreChecked

/-! The same physical Core call with its unrounded syntactic allowance.
The outer padding of boundedCore contains no queries. -/
namespace AzizMackenzie.RelativeCosts
open Target Physical MeasuredExits ExtractionMarks SubCoreMachine
open SuffixCut CoreGridGeometry MainSchedule ConnectedCuts

private theorem verified_unlift {n k} (v : Profile n) (u : ℕ) (p : Program n k) :
    Verified v (CompileTrim.liftBy u p) → Verified v p := by
  induction p with
  | done => exact id
  | eval i a z next ih => exact fun h => ⟨h.1,ih _ h.2⟩
  | cut i a t next ih => exact fun h => ⟨h.1,fun x hx => ih _ (h.2 x hx)⟩

private theorem verified_unspare {n k l} (v : Profile n) (le : k≤l) (p : Program n k) :
    Verified v (spare le p) → Verified v p := by
  have casted {i j : ℕ} (e : i=j) (p : Program n i) :
      Verified v (cast (congrArg (Program n) e) p) → Verified v p := by cases e; exact id
  exact fun h => verified_unlift v _ _ (casted (Nat.sub_add_cancel le) _ h)

private noncomputable def callBody {n b} (cutter : Fin n) (input : SuffixCut.Table n)
    (next : MainSchedule.Answer n → Program n b) :
    Program n (ResidueGrid.height n (b+subCost n) (n-1)) :=
  ResidueGrid.equalParts cutter (n-1) input fun ls =>
    let t := labels ls
    let fail := fun (_ : Failure) => Program.done (fun _ => [])
    let callback := fun r => match decode cutter t r with
      | none => fail .noFreeLabel
      | some out => next (extractAnswer out)
    compile t fail callback (passes n (n-1)) (run (n-1) ⟨0,RootMeasured.initial t⟩ (rootRequest cutter))

noncomputable def tightCore (n : ℕ) : MainSchedule.Core n (coreCost n) where
  ask {b} i xs next := spare (by rw [ResidueGrid.height_eq]; simp [coreCost,Nat.add_assoc]) (callBody i xs next)

theorem tightCore_ok {n} (v : Profile n) (two : 2≤n) : Honest v (tightCore n) := by
  intro b i xs ht next post
  have whole := protocolCore_ok v two i xs ht next post
  have le : ResidueGrid.height n (b+subCost n) (n-1) ≤ b+(n^2)^(n+1) := by
    rw [ResidueGrid.height_eq]
    have cap := physical_query_ceiling n two
    change b + subCost n + (n-1)*(n+1) ≤ _
    unfold subCost
    omega
  have exactCost : ResidueGrid.height n (b+subCost n) (n-1) ≤ b+coreCost n := by
    rw [ResidueGrid.height_eq]; simp [coreCost,Nat.add_assoc]
  exact spare_ok exactCost (verified_unspare v le (callBody i xs next) whole)

end AzizMackenzie.RelativeCosts


