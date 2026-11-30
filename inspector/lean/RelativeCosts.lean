import ConnectedBudget
import ConnectedDriver

/-! Physical query costs in the two partial-allocation applications.
The SubCore allowance refers to n labels and at most n−1 noncutters.
Only Cut and Eval queries are counted. -/
namespace AzizMackenzie.RelativeCosts
open Target SubCoreMachine ConnectedCuts

def coreCost (n : ℕ) := subCost n + (n-1)*(n+1)
def connectedCost (n : ℕ) := visitsCost n 0 n + n
def prefixCost (n : ℕ) := n*coreCost n + n

theorem square_le (n : ℕ) (two : 2≤n) : n^2 ≤ subCost n := by
  have step : n-1=(n-2)+1 := by omega
  have pos : 0<passes n (n-1) := by rw [step,passes]; positivity
  have sq : n^2 ≤ quota n := by
    simpa [quota,pow_two] using (Nat.le_mul_of_pos_right (n*n) (Nat.succ_pos n))
  exact sq.trans (Nat.le_mul_of_pos_left _ pos)

theorem connected_exact (n : ℕ) :
    connectedCost n = n*(subCost n + n*n + 3*n*(n+1) + 1) := by
  simp only [connectedCost,visitsCost_eq,zero_add,turnCost,drawCost]; ring

theorem prefix_exact (n : ℕ) (hn : 0<n) : prefixCost n = n*(subCost n+n^2) := by
  have et : n-1+1=n := by omega
  have diff : (n-1)*(n+1)+1=n^2 := by nlinarith
  unfold prefixCost coreCost
  calc
    n*(subCost n+(n-1)*(n+1))+n = n*(subCost n+((n-1)*(n+1)+1)) := by ring
    _ = _ := by rw [diff]

/-- For an arbitrary black-box budget the separate cost of looking at
and splitting the input is explicit. -/
theorem contract (n F : ℕ) (two : 2≤n) (budget : subCost n ≤ F) :
    connectedCost n ≤ n*(F+6*n^2) ∧ prefixCost n ≤ n*(F+n^2) := by
  rw [connected_exact,prefix_exact n (by omega)]
  constructor
  · apply Nat.mul_le_mul_left
    have oo : n*n+3*n*(n+1)+1 ≤ 6*n^2 := by
      nlinarith [Nat.mul_le_mul_right n two]
    omega
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right budget _)

theorem relative (n F : ℕ) (two : 2≤n) (budget : subCost n ≤ F) :
    connectedCost n ≤ 7*n*F ∧ prefixCost n ≤ 2*n*F := by
  obtain ⟨c,p⟩ := contract n F two budget
  have sq := (square_le n two).trans budget
  constructor
  · calc
      _ ≤ n*(F+6*n^2) := c
      _ ≤ n*(F+6*F) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 6 sq) F)
      _ = _ := by ring
  · calc
      _ ≤ n*(F+n^2) := p
      _ ≤ n*(F+F) := Nat.mul_le_mul_left _ (Nat.add_le_add_left sq F)
      _ = _ := by ring

private theorem run_done {n k q a} (P : Profile n) (x : Allocation n) :
    Runs P (.done (k:=k) x) q a ↔ q=0 ∧ a=x := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done _

private theorem run_eval {n k q a} (P : Profile n) (i : Fin n) (s e : Point) (next : ℝ → Program n k) :
    Runs P (.eval i s e next) q a ↔ s≤e ∧ ∃ l, q=l+1 ∧ Runs P (next (value (P.μ i) s e)) l a := by
  constructor
  · intro h; cases h with | eval legal tail => exact ⟨legal,_,rfl,tail⟩
  · rintro ⟨legal,_,rfl,tail⟩; exact .eval legal tail

private theorem run_cut {n k q a} (P : Profile n) (i : Fin n) (s : Point) (t : ℝ) (next : Point → Program n k) :
    Runs P (.cut i s t next) q a ↔ ∃ x, Answers (P.μ i) s t x ∧ ∃ l, q=l+1 ∧ Runs P (next x) l a := by
  constructor
  · intro h; cases h with | cut legal tail => exact ⟨_,legal,_,rfl,tail⟩
  · rintro ⟨_,legal,_,rfl,tail⟩; exact .cut legal tail

/-- Adding unused query allowance preserves exactly the possible
transcripts, their returned allocations, and the number of queries. -/
theorem runs_lift {n k : ℕ} (P : Profile n) (u : ℕ) (p : Program n k) (q : ℕ) (a : Allocation n) :
    Runs P (CompileTrim.liftBy u p) q a ↔ Runs P p q a := by
  induction p generalizing q a with
  | done x => simp only [CompileTrim.liftBy,run_done]
  | eval i b e next ih => simp only [CompileTrim.liftBy,run_eval,ih]
  | cut i b t next ih => simp only [CompileTrim.liftBy,run_cut,ih]

theorem runs_spare {n k l} (P : Profile n) (eq : k≤l) (p : Program n k) (q : ℕ) (a : Allocation n) :
    Runs P (spare eq p) q a ↔ Runs P p q a := by
  have casted {i j : ℕ} (e : i=j) (p : Program n i) :
      Runs P (cast (congrArg (Program n) e) p) q a ↔ Runs P p q a := by cases e; rfl
  exact (casted (Nat.sub_add_cancel eq) _).trans (runs_lift P _ _ q a)

theorem height_of_run {n k q a} {P : Profile n} {p : Program n k} (r : Runs P p q a) : q ≤ k := by
  induction r with
  | done => exact Nat.zero_le _
  | eval _ _ ih => exact Nat.succ_le_succ ih
  | cut _ _ ih => exact Nat.succ_le_succ ih

end AzizMackenzie.RelativeCosts


