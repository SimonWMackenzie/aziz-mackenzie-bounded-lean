import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # The gap-removal loop in Main

A label specifies a snapshot piece and an observing agent, hence a fixed bonus.
One single-Core instruction is charged to the selected label. A different
selection or an intervening restart can only decrease the reference residue.
The proof bounds how often a label can be selected even when its selected
rounds are not consecutive. -/

namespace AzizMackenzie.GapCount

/-- Number of calls charged to this label among the first t loop executions. -/
def visits {m : ℕ} (pick : ℕ → Fin m) (i : Fin m) : ℕ → ℕ
  | 0 => 0
  | t + 1 => visits pick i t + if pick t = i then 1 else 0

theorem total_visits {m : ℕ} (pick : ℕ → Fin m) (t : ℕ) :
    ∑ i, visits pick i t = t := by
  induction t with
  | zero => simp [visits]
  | succ t ih => simp [visits, Finset.sum_add_distrib, ih]

/-- The coefficient q is (n-2)/n. At a selection t, b is inside the
two-sided printed gap for that label. The next reference value incorporates
its single Core contraction and any intervening shrinkage. No assumption is
made about the order of the labels or the spacing of selections. -/
theorem gap_selections {m B k : ℕ} (hB : 0 < B) {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (pick : ℕ → Fin m)
    (U : ℕ → Fin m → ℝ) (bonus : Fin m → ℝ)
    (nonnegative : ∀ t < k, ∀ i, 0 ≤ U t i)
    (monotone : ∀ t < k, ∀ i, U (t+1) i ≤ U t i)
    (contract : ∀ t < k, U (t+1) (pick t) ≤ q * U t (pick t))
    (gap : ∀ t < k, (q ^ B)^2 * U t (pick t) < bonus (pick t) ∧
      bonus (pick t) < Real.sqrt (q ^ B) * U t (pick t)) :
    (∀ i, visits pick i k ≤ 2*B) ∧ k ≤ m * (2*B) := by
  have invariant (i : Fin m) (t : ℕ) (ht : t ≤ k) :
      visits pick i t ≤ B*2 ∧
      (0 < visits pick i t → q^(B*2) * U t i < q^(visits pick i t) * bonus i) := by
    induction t with
    | zero => simp [visits]
    | succ t ih =>
      have hk : t < k := ht
      obtain ⟨hcount, hprev⟩ := ih hk.le
      by_cases hp : pick t = i
      · have hb := gap t hk
        have hc := contract t hk
        rw [hp] at hb hc
        have hupper : bonus i < U t i := by
          have hs : Real.sqrt (q^B) ≤ 1 := Real.sqrt_le_one.2 (pow_le_one₀ hq.le hq1)
          exact hb.2.trans_le (by simpa using
            mul_le_mul_of_nonneg_right hs (nonnegative t hk i))
        have hstrict : visits pick i t < B*2 := by
          by_contra hn
          have heq : visits pick i t = B*2 := by omega
          have hpos : 0 < visits pick i t := by omega
          have h := hprev hpos
          rw [heq] at h
          exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hupper.le
            (pow_nonneg hq.le _))) h
        simp only [visits, if_pos hp]
        refine ⟨by omega, fun _ => ?_⟩
        have active : q^(B*2) * U t i < q^(visits pick i t) * bonus i := by
          by_cases hz : visits pick i t = 0
          · simpa only [hz, pow_zero, one_mul, pow_mul] using hb.1
          · exact hprev (Nat.pos_of_ne_zero hz)
        calc
          q^(B*2) * U (t+1) i ≤ q^(B*2) * (q * U t i) :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg hq.le _)
          _ = q * (q^(B*2) * U t i) := by ring
          _ < q * (q^(visits pick i t) * bonus i) :=
            mul_lt_mul_of_pos_left active hq
          _ = q^(visits pick i t + 1) * bonus i := by rw [pow_succ]; ring
      · simp only [visits, if_neg hp, Nat.add_zero]
        exact ⟨hcount, fun h => lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (monotone t hk i) (pow_nonneg hq.le _)) (hprev h)⟩
  have per (i : Fin m) : visits pick i k ≤ 2*B := by
    simpa only [Nat.mul_comm B 2] using (invariant i k le_rfl).1
  refine ⟨per, ?_⟩
  calc
    k = ∑ i, visits pick i k := (total_visits pick k).symm
    _ ≤ ∑ _ : Fin m, 2*B := Finset.sum_le_sum (fun i _ => per i)
    _ = m * (2*B) := by simp

/-- When extraction must restart, the delimiter of the discrepant segment
was selected for having a small bonus. Once the completed pass certifies
that bonus large at the restored residue, nonincreasing pass references
prevent charging the same label on another restart. -/
theorem restart_selections {m k : ℕ} {f : ℝ} (hf : 0 ≤ f)
    (pick : Fin k → Fin m) (U : ℕ → Fin m → ℝ) (bonus : Fin m → ℝ)
    (smaller : ∀ i, Antitone (fun t => U t i))
    (before : ∀ t : Fin k, bonus (pick t) < f * U t.val (pick t))
    (after : ∀ t : Fin k, f * U (t.val + 1) (pick t) ≤ bonus (pick t)) :
    Function.Injective pick ∧ k ≤ m := by
  have noLater (a b : Fin k) (hab : a.val < b.val) : pick a ≠ pick b := by
    intro h
    have hbefore := before b
    rw [← h] at hbefore
    have hdec := mul_le_mul_of_nonneg_left
      (smaller (pick a) (Nat.succ_le_of_lt hab)) hf
    exact (not_lt_of_ge (hdec.trans (after a))) hbefore
  have inj : Function.Injective pick := by
    intro a b h
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ((noLater a b hlt) h).elim
    · exact Fin.ext heq
    · exact ((noLater b a hgt) h.symm).elim
  exact ⟨inj, by simpa using Fintype.card_le_of_injective pick inj⟩

#print axioms restart_selections
#print axioms gap_selections
end AzizMackenzie.GapCount

