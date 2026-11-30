import QueryContinuation
import OperationalCost
namespace AzizMackenzie.QueryContinuation
open Target Records Records.ContestBatch SubCoreMachine
variable {n k l : ℕ} (v : Profile n) (B : ℕ)

theorem mark {K : Type} [DecidableEq K] {d}
    (w : State (Fin n) K d) (ts : K → SuffixCut.Table n) (label : K) (i : Fin n)
    (target : Value d) (hidden : List ℕ) (head : ℕ) (tail : List ℕ)
    (x : State (Fin n) K (d+1) → Program n k) (y : State (Fin n) K (d+1) → Program n l)
    (h : ∀ data, Extends v B (x data) (y data)) :
    Extends v B (RecordQuery.run w ts label i target hidden head tail x)
      (RecordQuery.run w ts label i target hidden head tail y) := by
  unfold RecordQuery.run RecordTree.markTree
  dsimp only
  cases found : GapScan.locate ((trimLift w label i target).score i) (liftValue target 0) head tail with
  | none => exact both_done v B _ _
  | some row =>
    rcases row with ⟨pre,u,z,post⟩
    dsimp only
    split
    · exact pad_equal v B _ (h _)
    · split
      · exact pad_equal v B _ (h _)
      · apply suffix
        exact fun a vals => h _

theorem contest_step {K : Type} [DecidableEq K] (ts : K → SuffixCut.Table n) (margin : K → ℕ)
    (pair : Fin n × K) (w : Records.ContestBatch.Book (Fin n) K)
    (x : Records.ContestBatch.Book (Fin n) K → Program n k)
    (y : Records.ContestBatch.Book (Fin n) K → Program n l)
    (h : ∀ data, Extends v B (x data) (y data)) :
    Extends v B (ContestQuery.step ts margin pair w x) (ContestQuery.step ts margin pair w y) := by
  unfold ContestQuery.step
  split
  · split
    · exact both_done v B _ _
    · rename_i hidden tail e
      apply mark
      exact fun z => h _
  · exact pad_equal v B _ (h _)

theorem contest {K : Type} [DecidableEq K] (ts : K → SuffixCut.Table n) (margin : K → ℕ)
    (pairs : List (Fin n × K)) (w : Records.ContestBatch.Book (Fin n) K)
    (x : Records.ContestBatch.Book (Fin n) K → Program n k)
    (y : Records.ContestBatch.Book (Fin n) K → Program n l)
    (h : ∀ data, Extends v B (x data) (y data)) :
    Extends v B (ContestQuery.run ts margin pairs w x) (ContestQuery.run ts margin pairs w y) := by
  induction pairs generalizing w with
  | nil => exact h _
  | cons p ps ih => exact contest_step v B _ _ _ _ _ _ ih

theorem compile {R : Type} (ts : Fin n → SuffixCut.Table n) (ex : Failure → Program n k)
    (ey : Failure → Program n l) (x : R → Program n k) (y : R → Program n l)
    (err : ∀ e, Extends v B (ex e) (ey e)) (ret : ∀ r, Extends v B (x r) (y r))
    (fuel : ℕ) (s : Script n R) :
    Extends v B (SubCoreMachine.compile ts ex x fuel s) (SubCoreMachine.compile ts ey y fuel s) := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | ok r => exact pad_spare v B (ret r) _ _
    | fail e => exact pad_spare v B (err e) _ _
    | mark => exact pad_spare v B (err .badSize) _ _
  | succ fuel ih =>
    cases s with
    | ok r => exact pad_spare v B (ret r) _ _
    | fail e => exact pad_spare v B (err e) _ _
    | mark m a l w cont =>
      unfold SubCoreMachine.compile
      dsimp only
      split
      · apply pad_spare v B _ _ _
        exact contest v B _ _ _ _ _ _ (fun r => ih _)
      · exact pad_spare v B (err .badSize) _ _

end AzizMackenzie.QueryContinuation

namespace AzizMackenzie.OperationalCost
open Target PhysicalTarget SuffixCut SubCoreMachine
/-- The ordinary worst-case allowance, measured by stopping immediately
when the concrete SubCore returns its suffix assignments. -/
def Standalone (n F : ℕ) : Prop :=
  ∀ (p : Profile n) (i : Fin n) (t : Fin n → Table n),
    (∀ k, Physical.TableValid (profileVal p) (t k)) →
    (∀ k, IntervalLists.Ordered ((t k).map Physical.Cell.ends)) → Labels i t →
    ∀ q a, Runs p (raw i t (fun _ => .done (k:=0) (fun _ => []))
        (fun _ => .done (fun _ => []))) q a → q≤F

theorem actual_iff (n F : ℕ) : Actual n F ↔ Standalone n F := by
  constructor
  · intro h v i t valid ord labels q a r
    simpa using h v i t valid ord labels 0 _ _ q a r
  · intro h v i t valid ord labels b ex next q a r
    let stop := Program.done (k:=0) (fun _ : Fin n => [])
    have sim : QueryContinuation.Extends v b (raw i t (fun _ => stop) (fun _ => stop)) (raw i t ex next) :=
      QueryContinuation.compile v b _ _ _ _ _
        (fun e => QueryContinuation.finish v b _ _) (fun e => QueryContinuation.finish v b _ _) _ _
    obtain ⟨s,out,small,paid⟩ := sim q a r
    have upper := h v i t valid ord labels s out small
    omega

end AzizMackenzie.OperationalCost
