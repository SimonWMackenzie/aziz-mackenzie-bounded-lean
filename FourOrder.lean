import Main
import Mathlib.Data.Finset.Max

/-! The ordered-choice final branch of the post-double-domination protocol for
four agents, arXiv:1508.05143, Algorithm 2. All four residue pieces and their
values are known after the cutter and evaluation queries. -/
open MeasureTheory
namespace AzizMackenzie.FourOrder
open AzizMackenzie.Main

abbrev A := Fin 4

/-- Earlier participants never envy a later choice from the same draft. -/
def Greedy (v : A → A → ℝ) (k : ℕ) (p : Equiv.Perm A) : Prop :=
  ∀ i, i.val < k → ∀ j, i ≤ j → v i (p j) ≤ v i (p i)

private theorem extend {v : A → A → ℝ} {k : ℕ} (hk : k < 4)
    {p : Equiv.Perm A} (good : Greedy v k p) : ∃ q, Greedy v (k+1) q := by
  classical
  let a : A := ⟨k,hk⟩
  let s := Finset.univ.filter fun b : A => a ≤ b
  have ha : a ∈ s := by simp [s]
  obtain ⟨t, ht, best⟩ :=
    s.exists_max_image (fun j => v a (p j)) ⟨a,ha⟩
  have hat : a ≤ t := (Finset.mem_filter.mp ht).2
  refine ⟨(Equiv.swap a t).trans p, ?_⟩
  intro i hi j hij
  change v i (p (Equiv.swap a t j)) ≤ v i (p (Equiv.swap a t i))
  by_cases eq : i = a
  · subst i
    rw [Equiv.swap_apply_left]
    apply best
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : j = a
    · simp [h,hat]
    by_cases h' : j = t
    · simp [h']
    simpa [Equiv.swap_apply_of_ne_of_ne h h'] using hij
  · have lt : i < a := by
      have hle : i.val ≤ k := Nat.le_of_lt_succ hi
      exact lt_of_le_of_ne (show i ≤ a from hle) eq
    have it : i ≠ t := (lt_of_lt_of_le lt hat).ne
    rw [Equiv.swap_apply_of_ne_of_ne eq it]
    apply good i lt
    by_cases h : j = a
    · simpa [h] using (lt.le.trans hat)
    by_cases h' : j = t
    · simpa [h'] using lt.le
    simpa [Equiv.swap_apply_of_ne_of_ne h h'] using hij

/-- Successive best choices always produce a permutation of the four pieces. -/
theorem exists_assignment (v : A → A → ℝ) : ∃ p, Greedy v 4 p := by
  have h : ∀ k ≤ 4, ∃ p, Greedy v k p := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Equiv.refl _, fun _ h => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨p,hp⟩ := ih (by omega)
      exact extend (by omega) hp
  exact h 4 le_rfl

variable {X : Type*} [MeasurableSpace X]
variable (μ : A → Measure X) [∀ i, IsFiniteMeasure (μ i)]

/-- In the ordered-choice branch the fourth participant is the cutter.
The earlier choices of agents already dominated are harmless. The proof
returns four actual disjoint shares covering the old cake plus its residue. -/
theorem ordered_choice {C R : Set X} {old blocks : A → Set X}
    (hp : Division C old) (hq : Division R blocks) (apart : Disjoint C R)
    (hEF : EnvyFree μ old)
    (dom : ∀ i j : A, i ≠ 3 → j < i →
      (μ i).real (old j) + (μ i).real R ≤ (μ i).real (old i))
    (cut : ∀ j k, (μ 3).real (blocks j) = (μ 3).real (blocks k)) :
    ∃ p : Equiv.Perm A, Division (C ∪ R) (combine old (blocks ∘ p)) ∧
      EnvyFree μ (combine old (blocks ∘ p)) := by
  obtain ⟨p,h⟩ := exists_assignment (fun i j => (μ i).real (blocks j))
  have hd : Division R (blocks ∘ p) := by
    refine ⟨fun i => hq.measurable _, fun i j hij => hq.disjoint _ _ (fun e => hij (p.injective e)), ?_⟩
    ext x
    rw [← hq.covers]
    simp only [Set.mem_iUnion,Function.comp_apply]
    exact ⟨fun ⟨i,hi⟩ => ⟨p i,hi⟩, fun ⟨j,hj⟩ => ⟨p.symm j, by simpa using hj⟩⟩
  refine ⟨p, combine_division hp hd apart, ?_⟩
  intro i j
  rw [combine_value μ hp hd apart, combine_value μ hp hd apart]
  change (μ i).real (old j) + (μ i).real (blocks (p j)) ≤
    (μ i).real (old i) + (μ i).real (blocks (p i))
  by_cases earlier : j < i
  · by_cases last : i = 3
    · subst i
      exact add_le_add (hEF 3 j) (cut _ _).le
    · have small : (μ i).real (blocks (p j)) ≤ (μ i).real R :=
        measureReal_mono (hq.within _)
      have added : 0 ≤ (μ i).real (blocks (p i)) := measureReal_nonneg
      linarith [dom i j last earlier]
  · exact add_le_add (hEF i j) (h i i.isLt j (le_of_not_gt earlier))

end AzizMackenzie.FourOrder

