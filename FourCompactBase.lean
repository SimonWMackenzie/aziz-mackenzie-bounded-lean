import FourCompactFinish
import FourGuarded
import FourLeaf

/-! The historical four-agent basis with the repaired tie and correction
rules and deferred recording. Starting from an unmeasured unit cake uses
four initial Evals, at most twenty 24-query Core calls, and at most twelve
final queries. Every internal node is a physical Cut or Eval query. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace AzizMackenzie.FourCompactBase
open Target FourPhase FourStage FourPhases FourSets FourInventory
abbrev A := Fin 4
abbrev Table := FourMarks.Table

def roster : List A := [0,1,2,3]

noncomputable def onResidue {k} (opts : Options) (xs : Table) (next : (A → Table) → Program 4 k) :
    Program 4 (k+492) :=
  FourGuarded.run opts roster (fun _ => []) xs (fun a r => FourCompactFinish.run a r next)

theorem onResidue_ok {k} (P : Profile 4) (opts : Options) (xs : Table)
    (val : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (ord : IntervalLists.Ordered (ends xs)) (next : (A → Table) → Program 4 k)
    (post : ∀ a, Stage P xs a [] → Fair a → Verified P (next a)) :
    Verified P (onResidue opts xs next) := by
  apply FourGuarded.run_ok P opts roster xs _ xs ∅ (FourPhases.empty P xs val ord)
  intro a r h
  have every : roster.toFinset ∪ ∅ = Finset.univ := by decide +kernel
  rw [every] at h
  exact FourCompactFinish.run_ok P xs a r h next post

noncomputable def tree (opts : Options) : Program 4 496 :=
  CompileTrim.readCell start finish (fun c => onResidue opts [c] (fun a => .done (k:=0) (FourLeaf.terminal a)))

/-- Literal completeness, literal disjointness, and envy-freeness for every
finite atomless valuation profile and every legal response on a plateau. -/
theorem verified (opts : Options) (P : Profile 4) : Verified P (tree opts) := by
  apply CompileTrim.readCell_ok P start finish (show (0:ℝ) ≤ 1 by norm_num)
  intro c ce good
  have val : Physical.TableValid (PhysicalTarget.profileVal P) [c] := fun d h => (List.mem_singleton.mp h) ▸ good
  have ord : IntervalLists.Ordered (ends [c]) := by simp [ends,IntervalLists.Ordered]
  apply onResidue_ok P _ _ val ord
  intro a stage fair
  have regionEq : region a = Set.Ioc (0:ℝ) 1 := by
    simpa [points,unionCells,ce,start,finish] using stage.cover
  apply FourLeaf.finish P a stage.valid (by simpa only [regionEq] using stage.pieces)
  intro i j
  rw [←stage.measured,←stage.measured]
  exact fair i j

def defaults : Options := ⟨fun c i => Equiv.swap 3 (orderCutter c i.castSucc),
  fun _ _ => Equiv.refl _, fun _ => none⟩

theorem bounded (P : Profile 4) :
    ∃ (used : ℕ) (allocation : Allocation 4), Runs P (tree defaults) used allocation ∧
      used ≤ 496 ∧ IsAllocation P.μ allocation := by
  have h := verified defaults P
  obtain ⟨u,a,trace⟩ := run_exists P _ h
  exact ⟨u,a,trace,run_correct trace h⟩

/-- Every possible run, including every admissible mark on a plateau,
terminates within the original standalone ceiling of 584. -/
theorem historical_ceiling (options : Options) (P : Profile 4) {u a} (r : Runs P (tree options) u a) :
    u ≤ 584 ∧ IsAllocation P.μ a := by
  obtain ⟨h,correct⟩ := run_correct r (verified options P)
  exact ⟨h.trans (by decide),correct⟩

#print axioms historical_ceiling
#print axioms verified
#print axioms bounded
end AzizMackenzie.FourCompactBase






