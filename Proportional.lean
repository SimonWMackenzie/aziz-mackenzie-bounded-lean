import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Proportionality after every agent has cut

In round `t`, `award t i j` is agent `i`'s physical value for the part
allocated to `j`, and `remaining t i` is its value for the entering
residue. Finite additivity for the disjoint pieces of the round is the
balance equation. Every envy-free round gives a lower bound on each
agent's share of the value allocated so far. At its turn as cutter, the
agent obtains one nth of the entire then-entering residue.
-/

namespace AzizMackenzie.Proportional

open Finset

variable {n : ℕ} (award : ℕ → Fin n → Fin n → ℝ) (remaining : ℕ → Fin n → ℝ)

/-- Value allocated to one participant, in the eyes of another, before round `k`. -/
def total (k : ℕ) (i j : Fin n) : ℝ := ∑ t ∈ range k, award t i j

/-- The earlier rounds for which the agent was the cutter. -/
def turns (cutter : ℕ → Fin n) (t : ℕ) (i : Fin n) : Finset ℕ :=
  (range t).filter fun u => cutter u = i

/-- Main chooses an agent who has been cutter the fewest times. Any such
choice rule lets every agent cut within the first n rounds. -/
theorem least_used_serves (cutter : ℕ → Fin n)
    (least : ∀ t < n, ∀ j, (turns cutter t (cutter t)).card ≤ (turns cutter t j).card)
    (i : Fin n) : ∃ t < n, cutter t = i := by
  classical
  by_contra ho
  have absent (t : ℕ) (ht : t < n) : turns cutter t i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hut, hc⟩ := mem_filter.mp hu
    exact ho ⟨u, (mem_range.mp hut).trans ht, hc⟩
  have fresh (s t : ℕ) (hst : s < t) (ht : t < n) : cutter s ≠ cutter t := by
    intro he
    have hs : s ∈ turns cutter t (cutter t) := mem_filter.mpr ⟨mem_range.mpr hst, he⟩
    have hp := card_pos.mpr ⟨s, hs⟩
    have bound := least t ht i
    rw [absent t ht, card_empty] at bound
    exact (not_lt_of_ge bound) hp
  let f : Fin n → Fin n := fun j => cutter j.val
  have hinj : Function.Injective f := by
    intro a b he
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with hab | hab | hba
    · exact False.elim (fresh _ _ hab b.isLt he)
    · exact hab
    · exact False.elim (fresh _ _ hba a.isLt he.symm)
  obtain ⟨j, hj⟩ := (Finite.surjective_of_injective hinj) i
  exact ho ⟨j.val, j.isLt, hj⟩

theorem total_succ (k : ℕ) (i j : Fin n) :
    total award (k + 1) i j = total award k i j + award k i j := by
  simp [total, sum_range_succ]

/-- At each prefix of a run, an observer's own share accounts for at
least a 1/n fraction of everything removed from the residue. -/
theorem prefix_bound {m : ℕ}
    (balance : ∀ t < m, ∀ i, remaining t i = remaining (t + 1) i + ∑ j, award t i j)
    (envyFree : ∀ t < m, ∀ i j, award t i j ≤ award t i i)
    (i : Fin n) (k : ℕ) (hk : k ≤ m) :
    remaining 0 i ≤ remaining k i + (n : ℝ) * total award k i i := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have hkm : k < m := hk
    have hind := ih hkm.le
    have hsum : (∑ j, award k i j) ≤ (n : ℝ) * award k i i := by
      calc
        _ ≤ ∑ _j : Fin n, award k i i := sum_le_sum fun j _ => envyFree k hkm i j
        _ = _ := by simp [nsmul_eq_mul]
    rw [total_succ]
    nlinarith [balance k hkm i]

/-- Whenever every agent has taken at least one cutter turn, the
accumulated physical allocation is envy-free and proportional. The
special case `m = n` is the first sweep in Main and the first partial
allocation result. -/
theorem sweep {m : ℕ} (hn : 0 < n) (cutter : ℕ → Fin n)
    (balance : ∀ t < m, ∀ i, remaining t i = remaining (t + 1) i + ∑ j, award t i j)
    (nonneg : ∀ t < m, ∀ i, 0 ≤ award t i i)
    (envyFree : ∀ t < m, ∀ i j, award t i j ≤ award t i i)
    (cuts : ∀ t < m, remaining t (cutter t) = (n : ℝ) * award t (cutter t) (cutter t))
    (served : ∀ i, ∃ t < m, cutter t = i) :
    (∀ i j, total award m i j ≤ total award m i i) ∧
    ∀ i, remaining 0 i / (n : ℝ) ≤ total award m i i := by
  constructor
  · intro i j
    exact sum_le_sum fun t ht => envyFree t (mem_range.mp ht) i j
  · intro i
    obtain ⟨t, ht, hc⟩ := served i
    have hb := prefix_bound award remaining balance envyFree i t ht.le
    have he := cuts t ht
    rw [hc] at he
    have hcut : remaining 0 i ≤ (n : ℝ) * total award (t + 1) i i := by
      rw [total_succ]
      nlinarith
    have hincl : range (t + 1) ⊆ range m := range_mono ht
    have hle : total award (t + 1) i i ≤ total award m i i :=
      sum_le_sum_of_subset_of_nonneg hincl fun r hr _ => nonneg r (mem_range.mp hr) i
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').mpr
    rw [mul_comm]
    exact hcut.trans (mul_le_mul_of_nonneg_left hle hn'.le)

/-- The first n calls of Main's stated least-used-cutter schedule.
The premises on each Core output are the physical partition, its envy
inequalities and the exact equal share of its cutter. -/
theorem initial_sweep (hn : 0 < n) (cutter : ℕ → Fin n)
    (least : ∀ t < n, ∀ j, (turns cutter t (cutter t)).card ≤ (turns cutter t j).card)
    (balance : ∀ t < n, ∀ i, remaining t i = remaining (t + 1) i + ∑ j, award t i j)
    (nonneg : ∀ t < n, ∀ i, 0 ≤ award t i i)
    (envyFree : ∀ t < n, ∀ i j, award t i j ≤ award t i i)
    (cuts : ∀ t < n, remaining t (cutter t) = (n : ℝ) * award t (cutter t) (cutter t)) :
    (∀ i j, total award n i j ≤ total award n i i) ∧
    ∀ i, remaining 0 i / (n : ℝ) ≤ total award n i i :=
  sweep award remaining hn cutter balance nonneg envyFree cuts (least_used_serves cutter least)

end AzizMackenzie.Proportional
