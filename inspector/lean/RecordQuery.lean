import RecordTree
import SuffixCut

/-! A complete symbolic mark on an ordered finite-union input label
with cached component values. The decision tree neither receives the
valuation profile nor consults counterfactual answers. -/

namespace AzizMackenzie.RecordQuery

open Target Records
variable {n budget d : ℕ} {K : Type} [DecidableEq K]

noncomputable def physical (p : Profile n) (tables : K → SuffixCut.Table n) :
    K → Fin n → ℝ → ℝ := fun k j x => SuffixCut.suffix p j (tables k) x

noncomputable def reader (i : Fin n) (xs : SuffixCut.Table n) :
    RecordTree.Reader n budget (n+1) :=
  fun _ _ _ _ target next => SuffixCut.run i xs target next

/-- The adjacent-gap requirements follow from actual Cut and Eval queries
on the full label. Strict target inequalities force every returned endpoint
to lie inside the gap, including when a physical component has a plateau. -/
theorem reader_ok (p : Profile n) (s : State (Fin n) K d)
    (tables : K → SuffixCut.Table n) (k : K) (i : Fin n) (t : ℝ)
    (valid : Physical.TableValid (PhysicalTarget.profileVal p) (tables k))
    (ord : IntervalLists.Ordered ((tables k).map Physical.Cell.ends)) :
    RecordTree.ReadsInterior p s k i t (physical p tables) (reader (budget:=budget) i (tables k)) := by
  intro u hu l hl _ lo hi next post
  apply SuffixCut.run_ok p i _ valid ord (s.endpoint u) (s.endpoint l) t lo hi
  intro x vals hu' hl' eqi mass
  exact post x vals ⟨hu'.le,hl'.le⟩ mass eqi

noncomputable def run (s : State (Fin n) K d) (tables : K → SuffixCut.Table n)
    (k : K) (i : Fin n) (b : Value d) (hidden : List ℕ) (head : ℕ) (tail : List ℕ)
    (next : State (Fin n) K (d+1) → Program n budget) : Program n (budget+(n+1)) :=
  RecordTree.markTree s k i b hidden head tail (reader i (tables k)) next

theorem run_ok (p : Profile n) (s : State (Fin n) K d) (tables : K → SuffixCut.Table n)
    (k : K) (i : Fin n) (b : Value d) (hidden : List ℕ) (head : ℕ) (mid : List ℕ) (last : ℕ)
    (parts : s.chain k = hidden ++ head :: (mid ++ [last]))
    (affords : b ≤ s.score i head) (positive : s.score i last < b)
    (scores : Valid s (physical p tables))
    (valid : Physical.TableValid (PhysicalTarget.profileVal p) (tables k))
    (ord : IntervalLists.Ordered ((tables k).map Physical.Cell.ends))
    (next : State (Fin n) K (d+1) → Program n budget)
    (post : ∀ r, RecordTree.Marked s k i b (physical p tables) r →
      (∃ cut : ℝ → ℝ → ℝ, mark s k i b hidden head (mid ++ [last]) cut (physical p tables k) = some r) →
      Verified p (next r)) :
    Verified p (run s tables k i b hidden head (mid ++ [last]) next) :=
  RecordTree.markTree_ok p s k i b hidden head mid last parts affords positive
    (physical p tables) scores (fun j => SuffixCut.suffix_antitone p j (tables k))
    (reader i (tables k)) (reader_ok p s tables k i _ valid ord) next post

end AzizMackenzie.RecordQuery
