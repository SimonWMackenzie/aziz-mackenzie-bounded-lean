import Reserve

/-! The exit from GoLeft. Every claim here measures all pieces from the
point of view of one observer comparing their allocation with one specified
recipient. Hence these arguments can be applied simultaneously to all
ordered pairs, without pooling independent observers' resources. -/

namespace AzizMackenzie.GoLeftReserve

/-- At termination the recipient either held the separating family
earlier, or currently holds it. The first alternative releases its booked
reserve; the second contributes its real snapshot gain. In either case
this row covers the whole stated surplus. -/
theorem separator_credit {K : Type*} (r : FrozenRow K) (k : K)
    (mem : k ∈ r.families) {margin : ℝ}
    (surplus : r.stripValue k (r.level k) + margin ≤ r.bonus k)
    (recipient : r.targetRank k < r.level k ∨
      r.targetRank k = r.level k ∧ r.occupied = k) :
    margin ≤ r.credit := by
  rcases recipient with past | ⟨_, current⟩
  · exact (terminal_margin (r.stripValue k) (r.bonus k) margin past surplus).trans
      (r.covers_buffer k mem)
  · subst k
    exact (show margin ≤ r.bonus r.occupied - r.stripValue r.occupied (r.level r.occupied)
      by linarith).trans r.holder_margin

/-- A significant untrimmed bonus buys at least the gross bonus less
the value of every released strip in the family. -/
theorem separator_credit_of_strip_bound {K : Type*} (r : FrozenRow K) (k : K)
    (mem : k ∈ r.families) {gross poolValue : ℝ}
    (advantage : gross ≤ r.bonus k)
    (prefixBound : r.stripValue k (r.level k) ≤ poolValue)
    (recipient : r.targetRank k < r.level k ∨
      r.targetRank k = r.level k ∧ r.occupied = k) :
    gross - poolValue ≤ r.credit :=
  separator_credit r k mem (by linarith) recipient

/-- Sum the realized *physical* gaps of all remaining rows. The cumulative
solvency invariant for this ordered pair and a single separating row
guarantee its entire net margin, even when other rows have negative
physical gaps. -/
theorem exit_margin {J K : Type*} (rows : Finset J) (row : J → FrozenRow K)
    (account : Account) (solvent : account.reserve ≤ account.frozenGap)
    (reserve_eq : account.reserve = rows.sum (fun j => (row j).released))
    {witness : J} (survives : witness ∈ rows) (k : K)
    (mem : k ∈ (row witness).families) {gross poolValue : ℝ}
    (advantage : gross ≤ (row witness).bonus k)
    (prefixBound : (row witness).stripValue k ((row witness).level k) ≤ poolValue)
    (recipient : (row witness).targetRank k < (row witness).level k ∨
      (row witness).targetRank k = (row witness).level k ∧ (row witness).occupied = k) :
    gross - poolValue ≤ account.frozenGap + rows.sum (fun j => (row j).actualGap) := by
  have hw := separator_credit_of_strip_bound (row witness) k mem advantage prefixBound recipient
  have hs : (row witness).credit ≤ rows.sum (fun j => (row j).credit) :=
    Finset.single_le_sum (f := fun j => (row j).credit) (fun j _ => (row j).nonneg) survives
  simp only [FrozenRow.credit, Finset.sum_add_distrib] at hs
  change gross - poolValue ≤ (row witness).actualGap + (row witness).released at hw
  linarith

/-- Any number of intervening Core calls, with their individual
envy inequalities and value-additive awards, retains the accumulated
comparison. This allows arbitrary reduction stages before recursion. -/
theorem intermediate_cores {start : ℝ} (gap own other : ℕ → ℝ)
    (rounds : ℕ) (init : start ≤ gap 0)
    (additions : ∀ t < rounds, gap (t+1) = gap t + (own t-other t))
    (envyFree : ∀ t < rounds, other t ≤ own t) : start ≤ gap rounds := by
  induction rounds with
  | zero => exact init
  | succ n ih =>
    have prior := ih (fun t ht => additions t (by omega)) (fun t ht => envyFree t (by omega))
    linarith [additions n (by omega), envyFree n (by omega)]

/-- Relative to an extraction pass starting with residue value U, a gross
gap αU and total prefix charge at most βU cover a final residue at most
γU whenever β+γ≤α. Includes the case U=0. Giving any subset of that
residue to the target can no longer produce envy. -/
theorem exit_dominates_after_shrinking {U α β γ gross poolValue : ℝ}
    (hu : 0 ≤ U) (cutoffs : β + γ ≤ α) (significant : α * U ≤ gross)
    (pool : poolValue ≤ β * U) (gap own other : ℕ → ℝ) (rounds : ℕ)
    (exit : gross - poolValue ≤ gap 0)
    (additions : ∀ t < rounds, gap (t+1) = gap t + (own t-other t))
    (envyFree : ∀ t < rounds, other t ≤ own t) {residue awardToTarget : ℝ}
    (smaller : residue ≤ γ * U) (subset : awardToTarget ≤ residue) :
    awardToTarget ≤ gap rounds := by
  have lasting := intermediate_cores gap own other rounds exit additions envyFree
  have hm := mul_le_mul_of_nonneg_right cutoffs hu
  rw [add_mul] at hm
  linarith

/-- Numerical slack for the paper's final 2B cutter calls. If four
times n²β is at most one, a significant √β bonus covers the at most n
strips of size β and still pays for a residue of size β². -/
theorem prefix_and_final_shrink {n b : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (small : 4*n^2*b ≤ 1) : n*b + b^2 ≤ Real.sqrt b := by
  let s := Real.sqrt b
  have hs : 0 ≤ s := Real.sqrt_nonneg b
  have hs2 : s^2 = b := Real.sq_sqrt hb
  have hn0 : 0 ≤ n := by linarith
  have scaled : (n*s)^2 ≤ (1/2:ℝ)^2 := by
    rw [mul_pow, hs2]
    linarith
  have hns : n*s ≤ 1/2 := by
    by_contra! h
    have hh := mul_pos (show 0 < n*s-1/2 by linarith)
      (show 0 < n*s+1/2 by positivity)
    nlinarith
  have shalf : s ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right hn hs
    linarith
  have smallsq := mul_le_mul_of_nonneg_right shalf hs
  have scaledB := mul_le_mul_of_nonneg_right hns hs
  have hble : b ≤ 1 := by nlinarith
  have bsq := mul_le_mul_of_nonneg_right hble hb
  change _ ≤ s
  calc
    n*b + b^2 = (n*s)*s + b^2 := by rw [← hs2]; ring
    _ ≤ s := by nlinarith

/-- The extraction estimate Mβ<1/(2n) already suffices to certify this
slack as soon as M≥2n. -/
theorem slack_of_extraction_estimate {n m b : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (many : 2*n ≤ m) (small : m*b < 1/(2*n)) :
    n*b+b^2 ≤ Real.sqrt b := by
  have hpos : 0 < 2*n := by linarith
  have hs := (lt_div_iff₀ hpos).mp small
  have lower := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right many hb) hpos.le
  apply prefix_and_final_shrink hn hb
  nlinarith
/-- Combining the surviving snapshot, the accumulated account, and the
physical contraction yields domination without a separate hypothesis on
the advantage at the end of GoLeft. -/
theorem separation_dominates {J K : Type*} (rows : Finset J) (row : J → FrozenRow K)
    (account : Account) (solvent : account.reserve ≤ account.frozenGap)
    (reserve_eq : account.reserve = rows.sum (fun j => (row j).released))
    {witness : J} (survives : witness ∈ rows) (k : K)
    (mem : k ∈ (row witness).families) {n m b U : ℝ}
    (hn : 1 ≤ n) (hb : 0 ≤ b) (hu : 0 ≤ U) (many : 2*n ≤ m)
    (small : m*b < 1/(2*n))
    (significant : Real.sqrt b * U ≤ (row witness).bonus k)
    (strips : (row witness).stripValue k ((row witness).level k) ≤ (n*b)*U)
    (recipient : (row witness).targetRank k < (row witness).level k ∨
      (row witness).targetRank k = (row witness).level k ∧ (row witness).occupied = k)
    (gap own other : ℕ → ℝ) (rounds : ℕ)
    (start : gap 0 = account.frozenGap + rows.sum (fun j => (row j).actualGap))
    (additions : ∀ t < rounds, gap (t+1) = gap t + (own t-other t))
    (envyFree : ∀ t < rounds, other t ≤ own t) {residue awardToTarget : ℝ}
    (shrunk : residue ≤ b^2*U) (subset : awardToTarget ≤ residue) :
    awardToTarget ≤ gap rounds := by
  have h := exit_margin rows row account solvent reserve_eq survives k mem
    significant strips recipient
  rw [← start] at h
  exact exit_dominates_after_shrinking hu (slack_of_extraction_estimate hn hb many small)
    le_rfl le_rfl gap own other rounds h additions envyFree shrunk subset
#print axioms separation_dominates
#print axioms exit_margin
#print axioms exit_dominates_after_shrinking
end AzizMackenzie.GoLeftReserve
