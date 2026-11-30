import Mathlib

/-!
# The corrected Discrepancy comparisons

Here r and e are one agent's values for the current residue and the piece kept
apart. U denotes the starting residue for one extraction pass. Previously extracted
pieces are restored before any Core calls, so Discrepancy starts with U minus e.
-/

namespace AzizMackenzie.Discrepancy

def middle (n r e : ℝ) : Prop := r / n ≤ e ∧ e < n * r
def high (n r e : ℝ) : Prop := n * r ≤ e

theorem neutral {n : ℝ} : ¬ middle n 0 0 ∧ high n 0 0 := by
  simp [middle, high]

/-- At exit the complement of the high group lies strictly below the lower
boundary. Equality at either boundary has an unambiguous outcome. -/
theorem exit_partition {n r e : ℝ} (hexit : ¬ middle n r e) :
    high n r e ∨ e < r / n := by
  by_cases h : n * r ≤ e
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge (fun hlow => hexit ⟨hlow, lt_of_not_ge h⟩))

/-- One block of B Core calls with this agent as cutter moves a selected
agent out of the middle interval. The required contraction is f ≤ 1/n². -/
theorem block_makes_high {n f r e r' : ℝ} (hn : 0 < n) (hr : 0 ≤ r)
    (hf : n ^ 2 * f ≤ 1) (hblock : r' ≤ f * r) (hmid : middle n r e) :
    high n r' e := by
  unfold high
  calc
    n * r' ≤ n * (f * r) := mul_le_mul_of_nonneg_left hblock hn.le
    _ ≤ r / n := by
      apply (le_div_iff₀ hn).2
      calc
        n * (f * r) * n = (n^2 * f) * r := by ring
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hf hr
        _ = r := one_mul _
    _ ≤ e := hmid.1

theorem high_persists {n r r' e : ℝ} (hn : 0 ≤ n) (hshrink : r' ≤ r)
    (h : high n r e) : high n r' e :=
  (mul_le_mul_of_nonneg_left hshrink hn).trans h

/-- Counting actual loop iterations from their selected agents. Once charged,
an agent remains high throughout all later shrinking residues. -/
theorem loop_count {n k : ℕ} (r : ℕ → Fin n → ℝ) (e : Fin n → ℝ)
    (pick : Fin k → Fin n) (hmono : ∀ i, Antitone (fun t => r t i))
    (hmid : ∀ t : Fin k, middle n (r t.val (pick t)) (e (pick t)))
    (hpost : ∀ t : Fin k, high n (r (t.val + 1) (pick t)) (e (pick t))) :
    k ≤ n := by
  have hlt : ∀ a b : Fin k, a.val < b.val → pick a ≠ pick b := by
    intro a b hab hsame
    have h := high_persists (Nat.cast_nonneg n)
      ((hmono (pick a)) (Nat.succ_le_of_lt hab)) (hpost a)
    have hm := (hmid b).2
    rw [← hsame] at hm
    exact (not_lt_of_ge h) hm
  have hinj : Function.Injective pick := by
    intro a b h
    rcases lt_trichotomy a.val b.val with hab | hab | hab
    · exact ((hlt a b hab) h).elim
    · exact Fin.ext hab
    · exact ((hlt b a hab) h.symm).elim
  simpa using Fintype.card_le_of_injective pick hinj

/-- With one initially significant agent, the high group is nonempty at
exit, including when that agent has zero value for both pieces. -/
theorem significant_witness_high {n f U r e : ℝ} (hn : 1 ≤ n) (hr : 0 ≤ r)
    (hcore : r ≤ f * U) (hsig : f * U ≤ e) (hexit : ¬ middle n r e) :
    high n r e := by
  rcases exit_partition hexit with h | h
  · exact h
  · have hnpos : 0 < n := by linarith
    have hsmall : r / n ≤ r :=
      (div_le_iff₀ hnpos).2 (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hn)])
    exact (not_lt_of_ge (hsmall.trans (hcore.trans hsig)) h).elim

/-- A group of at most n agents receives an envy-free complete division of
its preferred part. Its proportional guarantee alone rules out envy towards
an agent receiving at most the whole other part. -/
theorem cross_group {n preferred other own rival : ℝ} (hn : 0 < n)
    (h : n * other ≤ preferred) (hown : preferred / n ≤ own)
    (hrival : rival ≤ other) : rival ≤ own := by
  exact hrival.trans (((le_div_iff₀ hn).2 (by simpa [mul_comm] using h)).trans hown)

/-- When there is no low agent, the delimiter's full bonus b is large even
after e is put back. The reference U' may be any later extraction-start residue
obtained by further allocations, including restoration of that pass's provisional
extractions. The coefficient g can be f or the upper gap coefficient. -/
theorem restart_charge {n g r e b U' : ℝ} (hn : 0 < n) (hg : 0 ≤ g)
    (hgap : g * (1 + n) ≤ n) (he : 0 ≤ e) (hhigh : high n r e)
    (hbonus : e ≤ b) (hfuture : U' ≤ r + e) : g * U' ≤ b := by
  have h : n * (g * (r + e)) ≤ n * e := by
    calc
      n * (g * (r + e)) = g * (n*r + n*e) := by ring
      _ ≤ g * (e + n*e) := mul_le_mul_of_nonneg_left (add_le_add hhigh (le_refl (n*e))) hg
      _ = (g * (1+n)) * e := by ring
      _ ≤ n * e := mul_le_mul_of_nonneg_right hgap he
  exact (mul_le_mul_of_nonneg_left hfuture hg).trans ((le_of_mul_le_mul_left h hn).trans hbonus)

/-- With significance tested on the current residue, restoring prior
extractions can weaken the significance ratio. It suffices that the witness
satisfies r ≤ n e after its initial block of cutter calls. -/
theorem dynamic_witness_high {n r e : ℝ} (hn : 0 < n) (h : r ≤ n * e)
    (hexit : ¬ middle n r e) : high n r e := by
  rcases exit_partition hexit with hh | hlow
  · exact hh
  · have hle : r / n ≤ e := (div_le_iff₀ hn).2 (by simpa [mul_comm] using h)
    exact (not_lt_of_ge hle hlow).elim

/-- R0 is the residue on which the witness saw e as significant. At most a
fraction loss of the pass-start value U had been provisionally extracted. -/
theorem restored_dynamic_ratio {n f loss U R0 r e : ℝ} (hn : 0 ≤ n) (hf : 0 ≤ f)
    (hU : 0 ≤ U) (hbudget : 1 ≤ n * (1 - loss)) (hleft : (1 - loss)*U ≤ R0)
    (hsig : f * R0 ≤ e) (hsweep : r ≤ f * U) : r ≤ n * e := by
  calc
    r ≤ f * U := hsweep
    _ ≤ (n * (1 - loss)) * (f * U) := by
      simpa using mul_le_mul_of_nonneg_right hbudget (mul_nonneg hf hU)
    _ = n * (f * ((1 - loss) * U)) := by ring
    _ ≤ n * (f * R0) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hleft hf) hn
    _ ≤ n * e := mul_le_mul_of_nonneg_left hsig hn

theorem insignificant_is_outside_high {n f r e : ℝ} (hfn : f ≤ n) (hr : 0 ≤ r)
    (hinsig : e < f * r) : ¬ high n r e :=
  not_le_of_gt (lt_of_lt_of_le hinsig (mul_le_mul_of_nonneg_right hfn hr))

/-- In the original Boolean's reset branch all agents see e ≥ f*r before
restoration. The delimiter's full bonus b is above the lower gap boundary
on the restored residue r+e. -/
theorem restored_above_lower_gap {f r e b : ℝ} (hf : 0 < f)
    (hsmall : f * (1 + f) < 1) (hrest : 0 < r + e)
    (hsig : f * r ≤ e) (hbonus : e ≤ b) : f ^ 2 * (r + e) < b := by
  have hepos : 0 < e := by
    by_contra! hnon
    have hrpos : 0 < r := by linarith
    linarith [mul_pos hf hrpos]
  calc
    f ^ 2 * (r + e) = f * (f * r + f * e) := by ring
    _ ≤ f * (e + f * e) := mul_le_mul_of_nonneg_left
      (add_le_add hsig (le_refl (f*e))) hf.le
    _ = (f * (1+f)) * e := by ring
    _ < 1 * e := mul_lt_mul_of_pos_right hsmall hepos
    _ = e := one_mul _
    _ ≤ b := hbonus

/-- Restoring the discrepant piece and then running the Main gap loop
charges a permanent upper-gap bonus. Covers a zero restored value too. -/
theorem gap_cleanup_charges {f g r e b U' : ℝ}
    (hf : 0 < f) (hsmall : f * (1 + f) < 1) (hrest : 0 ≤ r + e)
    (hsig : f * r ≤ e) (hbonus : e ≤ b) (hb : 0 ≤ b)
    (hg : 0 ≤ g) (hpost : U' ≤ r + e)
    (hexit : ¬ (f^2 * U' < b ∧ b < g * U')) : g * U' ≤ b := by
  rcases hrest.eq_or_lt with hz | hpos
  · have h := mul_le_mul_of_nonneg_left (hpost.trans_eq hz.symm) hg
    simpa using h.trans (by simpa using hb : g * 0 ≤ b)
  · have habove := restored_above_lower_gap hf hsmall hpos hsig hbonus
    have hf2 := mul_le_mul_of_nonneg_left hpost (sq_nonneg f)
    exact le_of_not_gt fun hlt => hexit ⟨hf2.trans_lt habove, hlt⟩

/-- Initial sweeps and the at most n paid loop blocks fit the printed bound
using the per-Core estimate Q rather than the looser n Q printed for n calls. -/
theorem block_query_count {n : ℕ} (hn : 2 ≤ n) (B Q : ℕ) :
    (n * B + n * B) * Q ≤ B * n * (n * Q) := by
  calc
    (n * B + n * B) * Q = 2 * (B * n * Q) := by ring
    _ ≤ n * (B * n * Q) := Nat.mul_le_mul_right _ hn
    _ = B * n * (n * Q) := by ring

end AzizMackenzie.Discrepancy
