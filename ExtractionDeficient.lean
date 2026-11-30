import CutterGap
import GoLeftGroup

namespace AzizMackenzie.GoLeftControl
open Finset

theorem short_without_two {n : ℕ} (names : List (Fin n)) (uniq : names.Nodup)
    (owner cutter : Fin n) (different : cutter ≠ owner) (noOwner : owner ∉ names)
    (noCut : cutter ∉ names) : names.length < n-1 := by
  classical
  let available := (univ : Finset (Fin n)).erase owner
  have sub : names.toFinset ⊆ available := by
    intro i hi
    apply mem_erase.mpr
    exact ⟨fun eq => noOwner (eq ▸ List.mem_toFinset.mp hi),mem_univ _⟩
  have strict : names.toFinset ⊂ available := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e =>
    noCut (List.mem_toFinset.mp (e ▸ mem_erase.mpr ⟨different,mem_univ _⟩))⟩
  simpa [available,List.toFinset_card_of_nodup uniq,card_erase_of_mem (mem_univ owner)] using card_lt_card strict

/-- Apply the Core cutter's surviving bonus on any one actually chosen snapshot.
Isomorphism gives the identical deficient label on every working snapshot. -/
theorem deficient_from_core {n : ℕ} (hn : 3 ≤ n) (c a : Fin n) (ne : a ≠ c)
    (v : Fin n → ℝ) (old U f : ℝ) (pos : 0 < U) (decreases : U ≤ old)
    (whole : v a = v c) (balance : old + ∑ j, v j = (n:ℝ)*v c)
    (scale : ((n:ℝ)-2)*f < 1)
    (extractors : Fin n → List (Fin n)) (noOwn : ∀ k, k ∉ extractors k)
    (distinct : ∀ k, (extractors k).Nodup)
    (requested : ∀ k, c ∈ extractors k → v c - v k < f*U) :
    ∃ k, (extractors k).length < n-1 := by
  obtain ⟨k,hk,gap⟩ := CutterGap.missing_value hn c a ne v old whole balance
  have positive : 0 < (n:ℝ)-2 := by
    apply sub_pos.mpr
    exact_mod_cast (show (2:ℕ)<n by omega)
  have absent : c ∉ extractors k := by
    intro mark
    have small := mul_lt_mul_of_pos_left (requested k mark) positive
    have tooSmall := mul_lt_mul_of_pos_right scale pos
    nlinarith
  exact ⟨k,short_without_two _ (distinct _) k c hk.symm (noOwn _) absent⟩

theorem parameter_scale {n : ℕ} (hn : 5 ≤ n) : let f : ℝ := (1-2/(n:ℝ)) ^ MainBounds.batches n
    ((n:ℝ)-2)*f < 1 := by
  intro f
  have nr : (5:ℝ) ≤ n := by exact_mod_cast hn
  have bound := (MainBounds.shrink_small hn).2
  change f < 1 / (4*(n:ℝ)^2) at bound
  have pos : 0 < 4*(n:ℝ)^2 := by positivity
  have lower : (n:ℝ)-2 ≤ 4*(n:ℝ)^2 := by nlinarith
  have s := mul_lt_mul_of_pos_left bound (show 0 < (n:ℝ)-2 by linarith)
  exact s.trans_le (by
    rw [mul_one_div]
    exact (div_le_one pos).mpr lower)

end AzizMackenzie.GoLeftControl

