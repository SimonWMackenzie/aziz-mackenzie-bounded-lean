import Mathlib.Tactic

/-! Numerical bounds for the Main Protocol. The paper's six-level query
bound, successively smaller parameters, recording charges and shrinkage
factor are all explicit here. The main theorem accepts counts, not a
protocol specification. -/

namespace AzizMackenzie.MainBounds

def snapshots (n : ℕ) := n ^ (n ^ (n ^ n))
def batches (n : ℕ) := n ^ snapshots n
def queryBound (n : ℕ) := n ^ batches n
def bonusCount (n : ℕ) := snapshots n * n * (n - 1)
def coreCount (n : ℕ) := snapshots n + 2 * batches n * bonusCount n +
  2 * n * batches n * (bonusCount n + 1) + 2 * n * batches n
def localCost (n : ℕ) := (3 * n + 3) *
  (584 + 8 * n * batches n * (bonusCount n + 1) * (n + 3 ^ n) + (bonusCount n + 1) ^ 2)

private theorem poly_aux (k : ℕ) : 2 * (k + 128) ^ 11 < 2 ^ (k + 128) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hg : (k + 129) ^ 11 ≤ 2 * (k + 128) ^ 11 := by ring_nf; omega
    change 2 * (k + 129) ^ 11 < 2 ^ ((k + 128) + 1)
    rw [pow_succ (2 : ℕ) (k + 128)]
    omega

private theorem poly_lt {x n : ℕ} (hx : 128 ≤ x) (hn : 2 ≤ n) :
    2 * x ^ 11 < n ^ x := by
  calc
    _ < 2 ^ x := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hx
      simpa only [hk, Nat.add_comm 128 k] using poly_aux k
    _ ≤ n ^ x := Nat.pow_le_pow_left hn x

private theorem first_bounds {n : ℕ} (hn : 5 ≤ n) :
    584 ≤ snapshots n ∧ n ≤ snapshots n ∧ 3 ^ n ≤ snapshots n ∧ n ^ 2 ≤ snapshots n := by
  have hh : n ≤ n ^ n := by
    calc
      n = n ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hc : n ≤ n ^ (n ^ n) := le_trans hh (Nat.pow_le_pow_right (by omega) hh)
  have h5 : n ^ 5 ≤ snapshots n := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by decide : 584 ≤ 5 ^ 5) ((Nat.pow_le_pow_left hn _).trans h5)
  · exact hh.trans (Nat.pow_le_pow_right (by omega) hc)
  · exact (Nat.pow_le_pow_left (by omega : 3 ≤ n) n).trans (Nat.pow_le_pow_right (by omega) hc)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem bonus_le {n : ℕ} (hn : 5 ≤ n) : bonusCount n + 1 ≤ (snapshots n) ^ 4 := by
  obtain ⟨hx, hnx, _, _⟩ := first_bounds hn
  let x := snapshots n
  change bonusCount n + 1 ≤ x ^ 4
  have hp : x * n * (n - 1) ≤ x * x * x := by
    gcongr
    omega
  have hex : 1 ≤ x ^ 3 := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have hx' : 2 ≤ x := by dsimp [x]; omega
  have hb : bonusCount n + 1 ≤ 2 * x ^ 3 := by
    unfold bonusCount
    change x * n * (n - 1) + 1 ≤ 2 * x ^ 3
    rw [show x * x * x = x ^ 3 by ring] at hp
    omega
  exact hb.trans (by simpa only [pow_succ x 3, mul_comm (x ^ 3) x] using
    Nat.mul_le_mul_right (x ^ 3) hx')

/-- Both coefficient comparisons used in the manuscript's local cost estimate. -/
theorem local_coefficients {n : ℕ} (hn : 5 ≤ n) :
    2 * (8 * n * (3 * n + 3) * (bonusCount n + 1) * (n + 3 ^ n)) < batches n ∧
    2 * (2 * (3 * n + 3) * (584 + (bonusCount n + 1) ^ 2)) < batches n := by
  let x := snapshots n
  obtain ⟨hx, hnx, h3, _⟩ := first_bounds hn
  change 584 ≤ x at hx
  change n ≤ x at hnx
  change 3 ^ n ≤ x at h3
  have hm : bonusCount n + 1 ≤ x ^ 4 := bonus_le hn
  have hp : 2 * x ^ 11 < batches n := poly_lt (by omega) (by omega)
  have hco : 2 * (3 * n + 3) ≤ x ^ 2 := by nlinarith
  have htail : n + 3 ^ n ≤ x ^ 2 := by nlinarith
  have hxs : 584 ≤ x ^ 8 := by
    apply le_trans hx
    calc
      x = x ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hm2 : (bonusCount n + 1) ^ 2 ≤ x ^ 8 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hm 2
  have hsum : 584 + (bonusCount n + 1) ^ 2 ≤ x ^ 9 := by
    calc
      _ ≤ 2 * x ^ 8 := by omega
      _ ≤ x * x ^ 8 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  constructor
  · apply lt_of_le_of_lt _ hp
    apply Nat.mul_le_mul_left
    calc
      _ ≤ x * x * x ^ 2 * x ^ 4 * x ^ 2 := by gcongr <;> omega
      _ = x ^ 10 := by ring
      _ ≤ x ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
  · apply lt_of_le_of_lt _ hp
    apply Nat.mul_le_mul_left
    calc
      _ ≤ x ^ 2 * x ^ 9 := Nat.mul_le_mul hco hsum
      _ = _ := by ring

private theorem batch_large {n : ℕ} (hn : 5 ≤ n) : 584 ≤ batches n := by
  obtain ⟨hx, _, _, _⟩ := first_bounds hn
  have h1 : 584 ≤ (snapshots n) ^ 11 := by
    apply le_trans hx
    calc
      snapshots n = snapshots n ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : 2 * (snapshots n) ^ 11 < batches n := poly_lt (by omega) (by omega)
  omega

theorem nodes_le {n : ℕ} (hn : 5 ≤ n) : (2 * n ^ 2) ^ (n + 1) ≤ batches n := by
  obtain ⟨_, _, _, h2⟩ := first_bounds hn
  have hb : 2 * n ^ 2 ≤ n ^ 3 := by
    calc
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ ≤ (n ^ 3) ^ (n + 1) := Nat.pow_le_pow_left hb _
    _ = n ^ (3 * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem cores_le {n : ℕ} (hn : 5 ≤ n) :
    coreCount n ≤ 8 * n * batches n * (bonusCount n + 1) := by
  obtain ⟨hx, _, _, _⟩ := first_bounds hn
  have hB : snapshots n ≤ batches n := by
    have h := poly_lt (n := n) (by omega : 128 ≤ snapshots n) (by omega)
    have ho : snapshots n ≤ snapshots n ^ 11 := by
      calc
        _ = snapshots n ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    exact by change snapshots n ≤ n ^ snapshots n; omega
  have h1 : batches n ≤ n * batches n := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : batches n * bonusCount n ≤ n * (batches n * bonusCount n) :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold coreCount
  nlinarith

theorem localCost_lt {n : ℕ} (hn : 5 ≤ n) : localCost n < (batches n) ^ 3 := by
  obtain ⟨ha, hf⟩ := local_coefficients hn
  have hB := batch_large hn
  let a := 8 * n * (3 * n + 3) * (bonusCount n + 1) * (n + 3 ^ n)
  let f := (3 * n + 3) * (584 + (bonusCount n + 1) ^ 2)
  have hfa : f < batches n := by
    rw [Nat.mul_assoc 2 (3 * n + 3)] at hf
    change 2 * (2 * f) < batches n at hf
    omega
  have haa : a ≤ batches n := by change 2 * a < batches n at ha; omega
  have hmul := Nat.mul_le_mul_right (batches n) haa
  have hcost : localCost n = f + a * batches n := by unfold localCost; dsimp [f,a]; ring
  rw [hcost]
  have hp : 0 < batches n := by omega
  calc
    _ ≤ batches n + batches n * batches n := Nat.add_le_add hfa.le hmul
    _ ≤ 2 * (batches n * batches n) := by nlinarith
    _ < batches n * (batches n * batches n) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by ring
/-- Multiplying the tree-size and local-cost envelopes stays below B'. -/
theorem main_bound {n nodes cost : ℕ} (hn : 5 ≤ n)
    (tree : nodes ≤ (2 * n ^ 2) ^ (n + 1)) (hlocal : cost ≤ localCost n) :
    nodes * cost < queryBound n := by
  have hB := batch_large hn
  have hp : 2 * (batches n) ^ 11 < queryBound n := poly_lt (by omega) (by omega)
  have h4 : batches n ^ 4 ≤ batches n ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ batches n * batches n ^ 3 :=
      Nat.mul_le_mul (tree.trans (nodes_le hn)) (hlocal.trans (localCost_lt hn).le)
    _ = batches n ^ 4 := by ring
    _ < queryBound n := by omega

/-- A Main execution's numerical call tree. Pad absent child calls by
empty leaves of cost zero. Children may have any strictly smaller
population. Oracle semantics and the local charging of actual operations
belong to the other protocol lemmas. -/
inductive QueryTree (branch perNode : ℕ) : ℕ → ℕ → Prop where
  | leaf (n q : ℕ) (hq : q ≤ perNode) : QueryTree branch perNode n q
  | node (k q : ℕ) (population costs : ℕ → ℕ) (hq : q ≤ perNode)
      (smaller : ∀ j < branch, population j ≤ k)
      (children : ∀ j < branch, QueryTree branch perNode (population j) (costs j)) :
      QueryTree branch perNode (k + 1) (q + ∑ j ∈ Finset.range branch, costs j)

theorem query_tree_bound {n q branch perNode : ℕ} (tr : QueryTree branch perNode n q) :
    q ≤ perNode * (branch + 1) ^ n := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    cases tr with
    | leaf _ q hq =>
      exact hq.trans (Nat.le_mul_of_pos_right _ (by positivity))
    | node k q population costs hq smaller children =>
      have hsum : (∑ j ∈ Finset.range branch, costs j) ≤ branch * (perNode * (branch + 1) ^ k) := by
        calc
          _ ≤ ∑ _ ∈ Finset.range branch, perNode * (branch + 1) ^ k := by
            apply Finset.sum_le_sum
            intro j hj
            have hsmall := smaller j (Finset.mem_range.mp hj)
            exact (ih _ (by omega) (children j (Finset.mem_range.mp hj))).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hsmall))
          _ = _ := by simp
      have hlocal : q ≤ perNode * (branch + 1) ^ k :=
        hq.trans (Nat.le_mul_of_pos_right _ (by positivity))
      rw [pow_succ]
      nlinarith

/-- The theorem with the actual smaller-child branching bound from Main.
Every choice of the child population and every choice of count within
the local budget is permitted at each node. -/
theorem main_recursion_queries {n q : ℕ} (hn : 5 ≤ n)
    (tr : QueryTree (n * (n - 1) + 2) (localCost n) n q) : q < queryBound n := by
  have hi : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hb : n * (n - 1) + 2 + 1 ≤ 2 * n ^ 2 := by nlinarith
  have hnode : (n * (n - 1) + 2 + 1) ^ n ≤ (2 * n ^ 2) ^ (n + 1) :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have hq := query_tree_bound tr
  rw [mul_comm (localCost n)] at hq
  exact hq.trans_lt (main_bound hn hnode le_rfl)
/-- For every nontrivial base population the tower already exceeds the
quoted upper bound of 584 base-protocol queries. -/
theorem base_queries {n : ℕ} (hn : 2 ≤ n) : 584 < queryBound n := by
  have lift (a e : ℕ) (ha : a ≤ e) : 2 ^ a ≤ n ^ e :=
    (Nat.pow_le_pow_left hn a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h4 : 4 ≤ n ^ n := lift 2 n hn
  have h16 : 16 ≤ n ^ (n ^ n) := lift 4 _ h4
  have h16' : 16 ≤ snapshots n := lift 4 _ (by omega)
  have h16'' : 16 ≤ batches n := lift 4 _ (by omega)
  exact (by decide : 584 < 2 ^ 10).trans_le (lift 10 _ (by omega))
/-- The intermediate bound used when charging all of GoLeft's proper
subproblems together. Here `k` is the largest child population. -/
theorem goLeft_subcalls_bound {k : ℕ} (hk : 4 ≤ k) :
    (k + 1) * k * (k + 2) * max (10 ^ 4) ((batches k) ^ 4) ≤ queryBound k := by
  let b := batches k
  have lift (a e : ℕ) (ha : a ≤ e) : 4 ^ a ≤ k ^ e :=
    (Nat.pow_le_pow_left hk a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h4 : 4 ≤ k ^ k := (by decide : 4 ≤ 4 ^ 4).trans (lift 4 _ hk)
  have h4' : 4 ≤ k ^ (k ^ k) := (by decide : 4 ≤ 4 ^ 4).trans (lift 4 _ h4)
  have hs16 : 16 ≤ snapshots k := lift 2 _ (by omega)
  have hb : 10000 ≤ b := (by decide : 10000 ≤ 4 ^ 7).trans (lift 7 _ (by omega))
  have hb2 : k ^ 2 ≤ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hk2 : k + 2 ≤ b := by nlinarith
  have hmax : max (10 ^ 4) (b ^ 4) ≤ b ^ 4 := by
    apply max_le _ le_rfl
    calc
      10 ^ 4 ≤ b := hb
      _ = b ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hpoly : 2 * b ^ 11 < queryBound k := poly_lt (by omega) (by omega)
  calc
    _ ≤ b * b * b * b ^ 4 := by gcongr <;> omega
    _ = b ^ 7 := by ring
    _ ≤ b ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := by omega
private theorem bernoulli_reciprocal (k : ℕ) {a : ℝ} (hi : a ≤ 1) :
    (1 + (k : ℝ) * a) * (1 - a) ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : (1 + ((k : ℝ) + 1) * a) * (1 - a) ≤ 1 + (k : ℝ) * a := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (sq_nonneg a)]
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((1 + ((k : ℝ) + 1) * a) * (1 - a)) * (1 - a) ^ k := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hs (pow_nonneg (by linarith) _)).trans ih

/-- The two smallness conditions used by the reordered extraction and
Discrepancy loops, including all C' snapshots. -/
theorem shrink_small {n : ℕ} (hn : 5 ≤ n) :
    let f : ℝ := (1 - 2 / (n : ℝ)) ^ batches n
    (bonusCount n : ℝ) * f < 1 / (2 * n) ∧ f < 1 / (4 * (n : ℝ)^2) := by
  let x := snapshots n
  obtain ⟨hx, hnx, _, _⟩ := first_bounds hn
  change 584 ≤ x at hx
  change n ≤ x at hnx
  have hmp : bonusCount n + 1 ≤ x ^ 4 := bonus_le hn
  have hpoly : 2 * x ^ 11 < batches n := poly_lt (by omega) (by omega)
  have hA : n ^ 2 * (bonusCount n + 1) ≤ x ^ 11 := by
    calc
      _ ≤ x ^ 2 * x ^ 4 := by gcongr
      _ = x ^ 6 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hC0 : n ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hnx _
  have hC : 4 * n ^ 3 ≤ x ^ 11 := by
    calc
      _ ≤ x * x ^ 3 := by gcongr; omega
      _ = x ^ 4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hN : n ^ 2 * (bonusCount n + 1) + 4 * n ^ 3 < batches n := by omega
  have hN' : (n : ℝ) ^ 2 * ((bonusCount n : ℝ) + 1) + 4 * (n : ℝ)^3 < (batches n : ℝ) := by
    exact_mod_cast hN
  have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hratio : (2 : ℝ) / (n : ℝ) < 1 := (div_lt_one hpos).mpr (by linarith)
  let f : ℝ := (1 - 2 / (n : ℝ)) ^ batches n
  change (bonusCount n : ℝ) * f < _ ∧ f < _
  have hf : 0 < f := pow_pos (by linarith) _
  have hq : (1 + (batches n : ℝ) * (2 / (n : ℝ))) * f ≤ 1 :=
    bernoulli_reciprocal _ hratio.le
  have h1 : 2 * (n : ℝ) * (bonusCount n : ℝ) < (batches n : ℝ) * (2 / n) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hpos).mpr
    nlinarith [show 0 ≤ (n : ℝ)^3 by positivity]
  have h2 : 4 * (n : ℝ)^2 < (batches n : ℝ) * (2 / n) := by
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hpos).mpr
    nlinarith [show 0 ≤ (n : ℝ)^2 * ((bonusCount n : ℝ) + 1) by positivity]
  constructor
  · apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
    calc
      _ = (2 * (n : ℝ) * (bonusCount n : ℝ)) * f := by ring
      _ < _ := (mul_lt_mul_of_pos_right (by linarith : 2 * (n : ℝ) * (bonusCount n : ℝ) <
        1 + (batches n : ℝ) * (2 / n)) hf).trans_le hq
  · apply (lt_div_iff₀ (by positivity : 0 < 4 * (n : ℝ)^2)).mpr
    rw [mul_comm f]
    exact (mul_lt_mul_of_pos_right (by linarith : 4 * (n : ℝ)^2 <
      1 + (batches n : ℝ) * (2 / n)) hf).trans_le hq
/-- On each isomorphic label the significant bonus covers all at most n
insignificant extractions and leaves enough margin for the final 2B
calls with this cutter. -/
theorem significant_margin {n : ℕ} (hn : 5 ≤ n) :
    let f : ℝ := (1 - 2 / (n : ℝ)) ^ batches n
    f ^ 2 ≤ Real.sqrt f - (n : ℝ) * f := by
  let f : ℝ := (1 - 2 / (n : ℝ)) ^ batches n
  change f ^ 2 ≤ Real.sqrt f - (n : ℝ) * f
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hf : 0 ≤ f := pow_nonneg (by
    have h2 := (div_lt_one hpos).mpr (by linarith : (2 : ℝ) < n)
    linarith) _
  have hs : f < 1 / (4 * (n : ℝ)^2) := (shrink_small hn).2
  have hlim := (lt_div_iff₀ (by positivity : 0 < 4 * (n : ℝ)^2)).mp hs
  have hlim' : ((2 * (n : ℝ)) * f)^2 ≤ f := by
    nlinarith [mul_le_mul_of_nonneg_right hlim.le hf]
  have hroot : 2 * (n : ℝ) * f ≤ Real.sqrt f := by
    nlinarith [Real.sq_sqrt hf, Real.sqrt_nonneg f,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * n) hf]
  have hf1 : f ≤ 1 := by
    have hp : 1 ≤ 4 * (n : ℝ)^2 := by nlinarith
    exact hs.le.trans ((div_le_one (by positivity)).mpr hp)
  have hnf : (n : ℝ) * f ≥ f := by
    simpa using mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ n) hf
  nlinarith [mul_le_mul_of_nonneg_right hf1 hf]
end AzizMackenzie.MainBounds
