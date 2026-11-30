import GoLeftMain
import MainCompact
import FourCompactBase

/-! The revised deterministic protocol of Aziz and Mackenzie. The query tree
is chosen from the number of agents before any agent's preferences are known. -/
namespace AzizMackenzie.BoundedCake
open Target MainSchedule

noncomputable def base : CompactSmall :=
  compactBases (FourCompactBase.tree FourCompactBase.defaults) (by decide)
    (FourCompactBase.verified FourCompactBase.defaults)

noncomputable def exchanges : CompactGoLeft where
  run n _ child := actualHandler n _ child
  ok _ h child ok := actualHandler_ok h child ok

noncomputable def protocol (n : ℕ) (hn : 0<n) : Program n (bound n) :=
  asPublished base exchanges n hn

/-- The Main Protocol is legal under every admissible reply, including on
intervals of zero value, and every leaf is a complete envy-free allocation. -/
theorem main : MainTarget protocol := publishedTarget base exchanges

/-- For each profile there is an execution. All executions stay within the
printed bound and cover the whole interval with disjoint envy-free shares. -/
theorem all_runs (n : ℕ) (hn : 0<n) (v : Profile n) :
    (∃ q a, Runs v (protocol n hn) q a) ∧
    ∀ q a, Runs v (protocol n hn) q a → q ≤ bound n ∧ IsAllocation v.μ a :=
  ⟨run_exists _ _ (main n hn v),fun _ _ run => run_correct run (main n hn v)⟩

#print axioms main
#print axioms all_runs
end AzizMackenzie.BoundedCake
