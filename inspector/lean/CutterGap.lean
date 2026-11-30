import Main
import MainBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A physical Core allocation with two whole pieces leaves a missing value on
at most n−2 recipient labels. At least one of them provides the unfinished
family needed to start GoLeft. -/
namespace AzizMackenzie.CutterGap
open scoped BigOperators
open MeasureTheory Finset

theorem missing_value {n : ℕ} (hn : 3 ≤ n) (c a : Fin n) (ne : a ≠ c)
    (v : Fin n → ℝ) (res : ℝ) (whole : v a = v c)
    (balance : res + ∑ j, v j = (n : ℝ) * v c) :
    ∃ k, k ≠ c ∧ res ≤ ((n : ℝ)-2)*(v c-v k) := by
  classical
  let others := ((univ : Finset (Fin n)).erase c).erase a
  have ha : a ∈ (univ : Finset (Fin n)).erase c := mem_erase.mpr ⟨ne,mem_univ _⟩
  have card : others.card = n-2 := by
    simp [others,card_erase_of_mem ha,card_erase_of_mem (mem_univ c)]
    omega
  have nonempty : others.Nonempty := card_pos.mp (by rw [card]; omega)
  let gap := fun k => v c - v k
  have all : ∑ k, gap k = res := by
    simp only [gap,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  have cut : gap c + (gap a + ∑ j ∈ others, gap j) = res := by
    rw [← all,←add_sum_erase univ gap (mem_univ c),
      ←add_sum_erase (univ.erase c) gap ha]
  obtain ⟨k,hk,best⟩ := exists_max_image others gap nonempty
  have estimate := sum_le_sum (s := others) (g := fun _ => gap k) best
  have balance' : ∑ j ∈ others, gap j = res := by simpa [gap,whole] using cut
  rw [balance',sum_const,nsmul_eq_mul,card,Nat.cast_sub (by omega : 2 ≤ n)] at estimate
  exact ⟨k,(mem_erase.mp (mem_erase.mp hk).2).1, by simpa [gap] using estimate⟩

theorem physical_gap {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 3 ≤ n) (c a : Fin n) (ne : a ≠ c) (input used rem : Set X)
    (award : Fin n → Set X) (part : Main.Division used award)
    (sep : Disjoint used rem) (meas : MeasurableSet rem) (cover : used ∪ rem = input)
    (cutter : μ.real input = n*μ.real (award c)) (whole : μ.real (award a) = μ.real (award c)) :
    ∃ k, k ≠ c ∧ μ.real rem ≤ ((n:ℝ)-2)*(μ.real (award c)-μ.real (award k)) := by
  apply missing_value hn c a ne (fun j => μ.real (award j)) _ whole
  have sum := (measureReal_iUnion_fintype part.disjoint part.measurable (μ := μ))
  rw [part.covers] at sum
  have add := measureReal_union (μ := μ) sep meas
  rw [cover] at add
  linarith

/-- The exact number of further turns in the manuscript's cutter remark. -/
theorem logarithmic_turns {a r : ℝ} (ha : 0 < a) (hr : 1 < r) :
    let k := ⌈Real.log a / Real.log r⌉₊
    a ≤ r^k := by
  intro k
  have pos := Real.log_pos hr
  have many : Real.log a / Real.log r ≤ (k:ℝ) := Nat.le_ceil _
  have m := (div_le_iff₀ pos).mp many
  exact (Real.log_le_log_iff ha (pow_pos (lt_trans zero_lt_one hr) _)).mp
    (by rwa [Real.log_pow])

theorem amplified {a r res bonus later : ℝ} (apos : 0 < a) (rate : 1 < r)
    (budget : res ≤ a*bonus) (bonus0 : 0 ≤ bonus)
    (smaller : later ≤ res / r^⌈Real.log a / Real.log r⌉₊) : later ≤ bonus := by
  have power := logarithmic_turns apos rate
  exact smaller.trans ((div_le_iff₀ (pow_pos (lt_trans zero_lt_one rate) _)).mpr
    (budget.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right power bonus0)))

end AzizMackenzie.CutterGap

