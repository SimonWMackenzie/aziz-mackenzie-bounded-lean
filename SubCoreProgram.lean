import SubCoreMachine
import RootMeasured

/-! Interpret the recursive SubCore machine on measured, possibly
disconnected input pieces using ordinary Cut and Evaluate queries only. -/
namespace AzizMackenzie.SubCoreMachine

open Records Target
variable {n b : ℕ} {R : Type}

def quota (n : ℕ) := n*n*(n+1)

def spare {j k : ℕ} (h : j ≤ k) (x : Program n j) : Program n k :=
  cast (congrArg (Program n) (Nat.sub_add_cancel h)) (CompileTrim.liftBy (k-j) x)

theorem spare_ok {j k : ℕ} {p : Profile n} (h : j ≤ k) {x : Program n j}
    (ok : Verified p x) : Verified p (spare h x) := by
  have transport {i l : ℕ} (e : i = l) (t : Program n i) (good : Verified p t) :
      Verified p (cast (congrArg (Program n) e) t) := by cases e; exact good
  exact transport (Nat.sub_add_cancel h) _ (CompileTrim.liftBy_ok p _ _ ok)

noncomputable def compile (tables : Id n → SuffixCut.Table n) (onFailure : Failure → Program n b)
    (next : R → Program n b) : (fuel : ℕ) → Script n R → Program n (b + fuel*quota n)
  | fuel, .ok y => spare (Nat.le_add_right _ _) (next y)
  | fuel, .fail e => spare (Nat.le_add_right _ _) (onFailure e)
  | 0, .mark _ _ _ _ _ => spare (by simp) (onFailure .badSize)
  | fuel+1, .mark margin players labels book cont =>
    let ps := players.product labels
    if h : ps.length ≤ n*n then
      let t := ContestQuery.run tables margin ps book fun z =>
        compile tables onFailure next fuel (cont z)
      spare (by
        rw [ContestQuery.height_eq, Nat.succ_mul]
        have hh := Nat.mul_le_mul_right (n+1) h
        unfold quota
        omega) t
    else spare (Nat.le_add_right _ _) (onFailure .badSize)

/-- The number of marking passes, with each roster and candidate list
bounded by n. The sharper paper estimates count trims inside those passes. -/
def passes (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => n*(1 + (n+1)*passes n d)

def rootRequest (cutter : Id n) : Call n where
  agents := (List.finRange n).filter (· != cutter)
  labels := List.finRange n
  margin k := 2*k.val
  benchmark _ := ⟨0,zeroValue 0⟩

/-- After the cutter's measured grid has been produced, SubCore begins
from the cached whole/empty records. Its continuation receives actual
suffix identifiers and actual physical endpoints for its noncutters. -/
noncomputable def core (cutter : Id n) (tables : Id n → SuffixCut.Table n)
    (onFailure : Failure → Program n b) (next : Reply n → Program n b) :
    Program n (b + passes n (n+1)*quota n) :=
  compile tables onFailure next _ (run (n+1) ⟨0,RootMeasured.initial tables⟩
    (rootRequest cutter))

end AzizMackenzie.SubCoreMachine
