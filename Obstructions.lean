import Mathlib

/-!
# Two local obstructions in the printed outer protocol

The statements use the guard of Algorithm 4 and the snapshot counts of Algorithm 5.
They distinguish calling a subroutine on its displayed input domain from reaching
that call in an execution of Main. No reachability of either branch from Main is assumed.
-/

namespace AzizMackenzie.Obstructions

/-- The inclusive while condition of Discrepancy, with the same possibly
zero residue and extracted-piece values as in the manuscript. -/
def guard {n : ℕ} (residue extracted : Fin n → ℝ) : Prop :=
  ∃ i, residue i / (n : ℝ) ≤ extracted i ∧ extracted i ≤ residue i * (n : ℝ)

theorem guard_of_zero_pair {n : ℕ} {r e : Fin n → ℝ} (i : Fin n)
    (hr : r i = 0) (he : e i = 0) : guard r e := by
  exact ⟨i, by simp [hr, he]⟩

/-- A zero-valued residue stays zero for this agent under any subsequent
sequence of nonnegative subresidues. The same agent witnesses the loop
condition at every time, for any choices inside later Core calls. -/
theorem guard_persists {n : ℕ} (r : ℕ → Fin n → ℝ) (e : Fin n → ℝ)
    (i : Fin n) (he : e i = 0) (hr : r 0 i = 0)
    (hn : ∀ t, 0 ≤ r t i) (hstep : ∀ t, r (t + 1) i ≤ r t i) :
    ∀ t, guard (r t) e := by
  have hz : ∀ t, r t i = 0 := by
    intro t
    induction t with
    | zero => exact hr
    | succ t ih => exact le_antisymm ((hstep t).trans_eq ih) (hn (t + 1))
  exact fun t => guard_of_zero_pair i (hz t) he

/-- Fractions of each of two half-intervals occupied by a piece. For an
agent with left-half mass a, both halves carry constant density. -/
def twoRegionValue (a left right : ℝ) : ℝ := a * left + (1 - a) * right

/-- Agent 0 assigns no mass to the extracted left half, agent 1 assigns half,
and all other agents assign a positive mass below the small-bonus threshold. -/
noncomputable def leftMass (f : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then 0 else if i = 1 then 1 / 2 else f ^ 3

theorem normalized_mixed_input {f : ℝ} (hf : 0 < f) (hsmall : f < 1 / 2) :
    (∀ i, 0 ≤ leftMass f i ∧ leftMass f i < 1 ∧
      twoRegionValue (leftMass f i) 1 1 = 1) ∧
    twoRegionValue (leftMass f 0) 1 0 = 0 ∧
    f ≤ twoRegionValue (leftMass f 1) 1 0 ∧
    (0 < twoRegionValue (leftMass f 2) 1 0 ∧
      twoRegionValue (leftMass f 2) 1 0 < f ^ 2) := by
  have hc : f ^ 3 < f ^ 2 := by
    calc
      f ^ 3 = f ^ 2 * f := by ring
      _ < f ^ 2 * 1 := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = f ^ 2 := mul_one _
  have hf1 : f < 1 := by linarith
  have hsq : f ^ 2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hf1) (show 0 < 1 + f by linarith)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold leftMass twoRegionValue
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact pow_nonneg hf.le _ | solve | norm_num | linarith
  · norm_num [leftMass, twoRegionValue]
  · norm_num [leftMass, twoRegionValue]
    linarith
  · have ha : leftMass f 2 = f ^ 3 := by simp [leftMass]
    simp only [ha, twoRegionValue, mul_one, mul_zero, add_zero]
    exact ⟨pow_pos hf _, hc⟩

/-- On the remaining right half all five agents' valuations are positive
multiples of length. An envy-free Core allocation gives the cutter one entire
equal piece. Consequently it uses the entire right half up to zero length.
The hypotheses are just these output properties, expressed in lengths. -/
theorem uniform_core_exhausts (a p : Fin 5 → ℝ) (cutter : Fin 5)
    (hpos : ∀ i, a i < 1) (hwhole : p cutter = 1 / 5)
    (hef : ∀ i, twoRegionValue (a i) 0 (p cutter) ≤ twoRegionValue (a i) 0 (p i))
    (hdisjoint : ∑ i, p i ≤ 1) :
    1 - ∑ i, p i = 0 := by
  have hpiece : ∀ i, (1 / 5 : ℝ) ≤ p i := by
    intro i
    have hi := hef i
    simp only [twoRegionValue, mul_zero, zero_add, hwhole] at hi
    exact le_of_mul_le_mul_left hi (sub_pos.mpr (hpos i))
  have ht : ∑ _i : Fin 5, (1 / 5 : ℝ) ≤ ∑ i, p i :=
    Finset.sum_le_sum fun i _ => hpiece i
  norm_num at ht
  linarith

/-- This mixed-significance input reaches a persistent true guard as soon as
one Core call supplies its promised envy-freeness and whole cutter share on
the right half. Subsequent shrinkage and the initial block of further Core
calls cannot restore a false guard. Time 0 here is immediately after that
first Core allocation. -/
theorem mixed_input_persistent_guard {f : ℝ} (hf : 0 < f) (hsmall : f < 1 / 2)
    (p : Fin 5 → ℝ) (cutter : Fin 5) (hwhole : p cutter = 1 / 5)
    (hef : ∀ i, twoRegionValue (leftMass f i) 0 (p cutter) ≤
      twoRegionValue (leftMass f i) 0 (p i))
    (hdisjoint : ∑ i, p i ≤ 1) (r : ℕ → Fin 5 → ℝ)
    (hinit : r 0 0 = twoRegionValue (leftMass f 0) 0 (1 - ∑ i, p i))
    (hn : ∀ t, 0 ≤ r t 0) (hstep : ∀ t, r (t + 1) 0 ≤ r t 0) :
    ∀ t, guard (r t) (fun i => twoRegionValue (leftMass f i) 1 0) := by
  obtain ⟨hs, hz, _, _⟩ := normalized_mixed_input hf hsmall
  have hall := uniform_core_exhausts (leftMass f) p cutter (fun i => (hs i).2.1)
    hwhole hef hdisjoint
  apply guard_persists r _ 0 hz _ hn hstep
  simpa [hall, twoRegionValue] using hinit

/-- A step in the first discard phase, recomputing the denominator's
numerator from the current set of snapshots as in the displayed loop. -/
def keep (s : ℕ) : ℕ := s - s / 5

theorem current_size_four_discards (x : ℕ) :
    keep (keep (keep (keep (625 * x)))) = 256 * x := by
  unfold keep
  omega

/-- The second discard phase asks one agent to select 5s/6 snapshots.
No integral count exists for any s of the form 4^a 5^b. -/
theorem impossible_second_count (a b : ℕ) :
    ¬ ∃ k : ℕ, 6 * k = 5 * (4 ^ a * 5 ^ b) := by
  rintro ⟨k, hk⟩
  have hd : 3 ∣ 5 * (4 ^ a * 5 ^ b) := by
    rw [← hk]
    exact ⟨2 * k, by omega⟩
  rcases Nat.prime_three.dvd_mul.mp hd with h5 | hrest
  · exact (by decide : ¬ 3 ∣ 5) h5
  rcases Nat.prime_three.dvd_mul.mp hrest with h4 | h5
  · exact (by decide : ¬ 3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow h4)
  · exact (by decide : ¬ 3 ∣ 5) (Nat.prime_three.dvd_of_dvd_pow h5)

/-- With 5^(b+4) initial snapshots, both plausible readings of the first
phase give an impossible count in the second phase. For the paper's choice
C = 5^(5^5), take b = 5^5 - 4. The first formula freezes the phase's initial
size for all four requests. The second recomputes it after each removal. -/
theorem first_attachment_impossible (b : ℕ) :
    (¬ ∃ k : ℕ, 6 * k = 5 * (5 ^ (b + 4) - 4 * (5 ^ (b + 4) / 5))) ∧
    (¬ ∃ k : ℕ, 6 * k = 5 * keep (keep (keep (keep (5 ^ (b + 4)))))) := by
  have hpow : 5 ^ (b + 4) = 625 * 5 ^ b := by rw [pow_add]; ring
  have hfixed : 5 ^ (b + 4) - 4 * (5 ^ (b + 4) / 5) = 5 ^ (b + 3) := by
    rw [hpow, pow_add]
    norm_num
    omega
  constructor
  · rw [hfixed]
    simpa using impossible_second_count 0 (b + 3)
  · rw [hpow, current_size_four_discards]
    exact impossible_second_count 4 b

end AzizMackenzie.Obstructions
