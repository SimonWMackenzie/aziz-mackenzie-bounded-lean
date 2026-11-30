import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # Combining the recursive allocations in Main

The pieces below are actual measurable sets, and each observer has a finite
measure on the common cake space (in particular this applies to an interval).
This file proves the two mathematical assembly rules used after recursion. The
protocol is responsible for producing the domination or discrepancy certificate
and for obtaining the child allocations. -/

open MeasureTheory
open scoped BigOperators

namespace AzizMackenzie.Main

variable {A X : Type*} [MeasurableSpace X]

/-- A complete partition of one physical region; labels outside a subgroup may
be given empty sets. There is no valuation condition in this definition. -/
structure Division (cake : Set X) (piece : A → Set X) : Prop where
  measurable : ∀ i, MeasurableSet (piece i)
  disjoint : ∀ i j, i ≠ j → Disjoint (piece i) (piece j)
  covers : (⋃ i, piece i) = cake

theorem Division.within {cake : Set X} {p : A → Set X} (h : Division cake p)
    (i : A) : p i ⊆ cake := by
  rw [← h.covers]
  exact Set.subset_iUnion p i

def EnvyFree (μ : A → Measure X) (p : A → Set X) : Prop :=
  ∀ i j, (μ i).real (p j) ≤ (μ i).real (p i)

/-- Each region contributes its holdings to the corresponding agent. -/
def combine (p q : A → Set X) (i : A) : Set X := p i ∪ q i

theorem combine_division {C R : Set X} {p q : A → Set X} (hp : Division C p)
    (hq : Division R q) (regions : Disjoint C R) :
    Division (C ∪ R) (combine p q) := by
  have cross (i j : A) : Disjoint (p i) (q j) :=
    regions.mono (hp.within i) (hq.within j)
  refine ⟨fun i => (hp.measurable i).union (hq.measurable i), ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hp.disjoint i j hij).notMem_of_mem_left hx hy
    · exact (cross i j).notMem_of_mem_left hx hy
    · exact (cross j i).notMem_of_mem_left hy hx
    · exact (hq.disjoint i j hij).notMem_of_mem_left hx hy
  · rw [← hp.covers, ← hq.covers]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, combine]
    constructor
    · rintro ⟨i, h | h⟩
      · exact Or.inl ⟨i, h⟩
      · exact Or.inr ⟨i, h⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr h⟩

variable (μ : A → Measure X) [∀ i, IsFiniteMeasure (μ i)]

theorem combine_value {C R : Set X} {p q : A → Set X} (hp : Division C p)
    (hq : Division R q) (regions : Disjoint C R) (i j : A) :
    (μ i).real (combine p q j) = (μ i).real (p j) + (μ i).real (q j) :=
  measureReal_union (regions.mono (hp.within j) (hq.within j)) (hq.measurable j)

theorem finish_envy_free {C R : Set X} {p q : A → Set X} (hp : Division C p)
    (hq : Division R q) (regions : Disjoint C R)
    (old : EnvyFree μ p) (new : EnvyFree μ q) :
    Division (C ∪ R) (combine p q) ∧ EnvyFree μ (combine p q) := by
  refine ⟨combine_division hp hq regions, ?_⟩
  intro i j
  rw [combine_value μ hp hq regions, combine_value μ hp hq regions]
  exact add_le_add (old i j) (new i j)

/-- Main returns after the dominating agents give the entire residue R to a
proper subgroup D. Old complete holdings cover C; the child partitions R and
settles envy among the members of D. Existing domination pays for the outside
agents' comparisons, including equality and a physically empty residue. -/
theorem finish_dominance {C R : Set X} {p q : A → Set X} (hp : Division C p)
    (hq : Division R q) (regions : Disjoint C R) (D : Set A)
    (old : EnvyFree μ p) (outsiders : ∀ i, i ∉ D → q i = ∅)
    (child : ∀ i ∈ D, ∀ j ∈ D, (μ i).real (q j) ≤ (μ i).real (q i))
    (dominates : ∀ i, i ∉ D → ∀ j ∈ D,
      (μ i).real (p j) + (μ i).real R ≤ (μ i).real (p i)) :
    Division (C ∪ R) (combine p q) ∧ EnvyFree μ (combine p q) := by
  refine ⟨combine_division hp hq regions, ?_⟩
  intro i j
  rw [combine_value μ hp hq regions, combine_value μ hp hq regions]
  by_cases hj : j ∈ D
  · by_cases hi : i ∈ D
    · exact add_le_add (old i j) (child i hi j hj)
    · rw [outsiders i hi, measureReal_empty, add_zero]
      exact (add_le_add (le_refl _) (measureReal_mono (μ := μ i) (hq.within j))).trans
        (dominates i hi j hj)
  · rw [outsiders j hj, measureReal_empty, add_zero]
    exact (old i j).trans (le_add_of_nonneg_right measureReal_nonneg)

omit [∀ i, IsFiniteMeasure (μ i)] in
/-- If a division among some of the agents is envy-free for observer i, i
gets at least one nth of the whole region, where n counts all labels, including
those receiving empty shares. -/
theorem proportional_share [Fintype A] {R : Set X} {p : A → Set X}
    (h : Division R p) (i : A)
    (pref : ∀ j, (μ i).real (p j) ≤ (μ i).real (p i)) :
    (μ i).real R ≤ (Fintype.card A : ℝ) * (μ i).real (p i) := by
  calc
    (μ i).real R = (μ i).real (⋃ j, p j) := congrArg _ h.covers.symm
    _ ≤ ∑ j, (μ i).real (p j) := measureReal_iUnion_fintype_le p
    _ ≤ ∑ _j : A, (μ i).real (p i) := Finset.sum_le_sum (fun j _ => pref j)
    _ = _ := by simp

/-- The discrepant piece E is divided among D and the other region R among
its complement. Preference for one's group region by the stated factor
bounds the *whole* opposite region by one's own child share. All comparisons
as well as physical completeness of the merged assignment are derived. -/
theorem finish_discrepancy [Fintype A] {E R : Set X} {p q : A → Set X}
    (he : Division E p) (hr : Division R q) (regions : Disjoint E R) (D : Set A)
    (noE : ∀ i, i ∉ D → p i = ∅) (noR : ∀ i ∈ D, q i = ∅)
    (epref : ∀ i ∈ D, ∀ j ∈ D, (μ i).real (p j) ≤ (μ i).real (p i))
    (rpref : ∀ i, i ∉ D → ∀ j, j ∉ D → (μ i).real (q j) ≤ (μ i).real (q i))
    (high : ∀ i ∈ D, (Fintype.card A : ℝ) * (μ i).real R ≤ (μ i).real E)
    (low : ∀ i, i ∉ D → (Fintype.card A : ℝ) * (μ i).real E ≤ (μ i).real R) :
    Division (E ∪ R) (combine p q) ∧ EnvyFree μ (combine p q) := by
  refine ⟨combine_division he hr regions, ?_⟩
  intro i j
  have hn : (0 : ℝ) < (Fintype.card A : ℝ) := by
    letI : Nonempty A := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  rw [combine_value μ he hr regions, combine_value μ he hr regions]
  by_cases hi : i ∈ D
  · have own (k : A) : (μ i).real (p k) ≤ (μ i).real (p i) := by
      by_cases hk : k ∈ D
      · exact epref i hi k hk
      · rw [noE k hk, measureReal_empty]
        exact measureReal_nonneg
    rw [noR i hi, measureReal_empty, add_zero]
    by_cases hj : j ∈ D
    · rw [noR j hj, measureReal_empty, add_zero]
      exact own j
    · rw [noE j hj, measureReal_empty, zero_add]
      exact (measureReal_mono (μ := μ i) (hr.within j)).trans
        (le_of_mul_le_mul_left ((high i hi).trans (proportional_share μ he i own)) hn)
  · have own (k : A) : (μ i).real (q k) ≤ (μ i).real (q i) := by
      by_cases hk : k ∈ D
      · rw [noR k hk, measureReal_empty]
        exact measureReal_nonneg
      · exact rpref i hi k hk
    rw [noE i hi, measureReal_empty, zero_add]
    by_cases hj : j ∈ D
    · rw [noR j hj, measureReal_empty, add_zero]
      exact (measureReal_mono (μ := μ i) (he.within j)).trans
        (le_of_mul_le_mul_left ((low i hi).trans (proportional_share μ hr i own)) hn)
    · rw [noE j hj, measureReal_empty, zero_add]
      exact own j

#print axioms finish_dominance
#print axioms finish_discrepancy
end AzizMackenzie.Main
