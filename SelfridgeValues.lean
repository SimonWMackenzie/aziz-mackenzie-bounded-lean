import Main

/-! Value comparisons for the three-agent Selfridge--Conway base case.
Agent 0 makes the equal initial pieces, agent 1 trims, and agent 2
chooses first. The holder of the trimmed piece chooses a trimming first;
the other noncutter divides the trimmings. All comparisons allow ties. -/
namespace AzizMackenzie.Selfridge

open MeasureTheory

abbrev Values := Fin 3 → Fin 3 → ℝ

private theorem cases_of_roles {h d : Fin 3}
    (roles : (h = 1 ∧ d = 2) ∨ (h = 2 ∧ d = 1)) (i : Fin 3) :
    i = 0 ∨ i = h ∨ i = d := by
  rcases roles with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp

/-- Agent 2 picks a favorite main piece. If agent 2 takes the trimmed
piece, agent 1 picks a favorite of the two regular pieces; one regular
piece is worth the trimming benchmark. Otherwise agent 1 takes the
trimmed piece, which is at least as valuable as either regular piece.
The cutter is left with a regular piece in both branches. -/
theorem first_choices (m : Values) (h d : Fin 3) (benchmark : ℝ)
    (roles : (h = 1 ∧ d = 2) ∨ (h = 2 ∧ d = 1))
    (chosen : ∀ j, m 2 j ≤ m 2 2)
    (trim_exact : m 1 h = benchmark)
    (regular_le : m 1 0 ≤ benchmark ∧ m 1 d ≤ benchmark)
    (regular_equal : m 1 0 = benchmark ∨ m 1 d = benchmark)
    (other_picks : d = 1 → m 1 0 ≤ m 1 d) :
    ∀ i j, i ≠ 0 → m i j ≤ m i i := by
  intro i j hi
  fin_cases i
  · exact (hi rfl).elim
  · have ht : ∀ x, m 1 x ≤ benchmark := by
      intro x
      rcases cases_of_roles roles x with rfl | rfl | rfl
      · exact regular_le.1
      · exact trim_exact.le
      · exact regular_le.2
    apply (ht j).trans
    rcases roles with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact trim_exact.ge
    · rcases regular_equal with he | he
      · exact he.ge.trans (other_picks rfl)
      · exact he.ge
  · exact chosen j

/-- The cutter has the value of the entire pool as an advantage over
the trimmed piece. The holder of that piece chooses first from the pool,
the cutter chooses second, and the divider values all three trimmings
equally. These choices guarantee every final pairwise comparison. -/
theorem final_values (m s : Values) (h d : Fin 3) (pool : ℝ)
    (roles : (h = 1 ∧ d = 2) ∨ (h = 2 ∧ d = 1))
    (main_best : ∀ i j, i ≠ 0 → m i j ≤ m i i)
    (cutter_equal : m 0 d = m 0 0)
    (cutter_trim : m 0 h + pool = m 0 0)
    (pool_bounds : 0 ≤ s 0 0 ∧ s 0 h ≤ pool)
    (holder_chooses : ∀ j, s h j ≤ s h h)
    (cutter_chooses : s 0 d ≤ s 0 0)
    (equal_scraps : ∀ j, s d j = s d d) :
    ∀ i j, m i j + s i j ≤ m i i + s i i := by
  have hne : h ≠ 0 ∧ d ≠ 0 := by
    rcases roles with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  intro i j
  rcases cases_of_roles roles i with hi | hi | hi <;> subst i
  · rcases cases_of_roles roles j with hj | hj | hj <;> subst j
    · exact le_rfl
    · linarith [pool_bounds.1, pool_bounds.2]
    · exact add_le_add cutter_equal.le cutter_chooses
  · exact add_le_add (main_best h j hne.1) (holder_chooses j)
  · exact add_le_add (main_best d j hne.2) (equal_scraps j).le

/-- Physical assembly. Every point belongs to exactly one final bundle.
The inequality for the cutter's value on the holder's trimming follows
from containment in the physical pool. -/
theorem finish_physical {X : Type*} [MeasurableSpace X]
    (μ : Fin 3 → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    {C R : Set X} {p q : Fin 3 → Set X} (hp : Main.Division C p)
    (hq : Main.Division R q) (regions : Disjoint C R)
    (h d : Fin 3) (roles : (h = 1 ∧ d = 2) ∨ (h = 2 ∧ d = 1))
    (main_best : ∀ i j, i ≠ 0 → (μ i).real (p j) ≤ (μ i).real (p i))
    (cutter_equal : (μ 0).real (p d) = (μ 0).real (p 0))
    (cutter_trim : (μ 0).real (p h) + (μ 0).real R = (μ 0).real (p 0))
    (holder_chooses : ∀ j, (μ h).real (q j) ≤ (μ h).real (q h))
    (cutter_chooses : (μ 0).real (q d) ≤ (μ 0).real (q 0))
    (equal_scraps : ∀ j, (μ d).real (q j) = (μ d).real (q d)) :
    Main.Division (C ∪ R) (Main.combine p q) ∧ Main.EnvyFree μ (Main.combine p q) := by
  refine ⟨Main.combine_division hp hq regions, ?_⟩
  have result := final_values (fun i j => (μ i).real (p j))
    (fun i j => (μ i).real (q j)) h d ((μ 0).real R) roles main_best cutter_equal
    cutter_trim ⟨measureReal_nonneg, measureReal_mono (hq.within h)⟩
    holder_chooses cutter_chooses equal_scraps
  intro i j
  simpa only [Main.combine_value μ hp hq regions] using result i j

end AzizMackenzie.Selfridge
