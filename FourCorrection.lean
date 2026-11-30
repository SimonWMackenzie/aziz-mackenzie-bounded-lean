import Mathlib

/-! Four-agent permutation and its compensation across four Core calls.
The significant label is owned by 0, the cutter is 3. When two labels
were contested the other is owned by 1. Values below are the values of
the actually awarded suffixes and whole pieces. -/
namespace AzizMackenzie.FourCorrection
open Finset
open scoped BigOperators
abbrev A := Fin 4

/-- An assignment uses every original piece once, moves the significant
piece to a different noncutter, keeps the cutter on a whole, and moves
each agent only along an acceptable edge. -/
def Rotation (R : A → A → Prop) (two : Bool) : Prop :=
  ∃ p : A → A, (∀ j, ∃! i, p i = j) ∧ p 0 ≠ 0 ∧
    (p 3 ≠ 0 ∧ (two = true → p 3 ≠ 1)) ∧ ∀ i, p i = i ∨ R i (p i)

/-- Four-vertex cycle for one contested label.
The cutter is 3, and label 0 must change hands. -/
theorem rotate_one (R : A → A → Prop)
    (out0 : R 0 1 ∨ R 0 2 ∨ R 0 3)
    (out1 : R 1 0 ∨ R 1 2 ∨ R 1 3)
    (out2 : R 2 0 ∨ R 2 1 ∨ R 2 3)
    (incoming0 : R 1 0 ∨ R 2 0) (whole1 : R 3 1)
    (whole2 : R 3 2) : Rotation R false := by
  have rotate01 (h0 : R 0 1) (h1 : R 1 0) : Rotation R false := by
    refine ⟨![1, 0, 2, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1
  have rotate012 (h0 : R 0 1) (h1 : R 1 2) (h2 : R 2 0) : Rotation R false := by
    refine ⟨![1, 2, 0, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  have rotate0132 (h0 : R 0 1) (h1 : R 1 3) (h2 : R 2 0) (h3 : R 3 2) : Rotation R false := by
    refine ⟨![1, 3, 0, 2], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
  have rotate021 (h0 : R 0 2) (h1 : R 1 0) (h2 : R 2 1) : Rotation R false := by
    refine ⟨![2, 0, 1, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  have rotate0231 (h0 : R 0 2) (h1 : R 1 0) (h2 : R 2 3) (h3 : R 3 1) : Rotation R false := by
    refine ⟨![2, 0, 3, 1], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
  have rotate02 (h0 : R 0 2) (h1 : R 2 0) : Rotation R false := by
    refine ⟨![2, 1, 0, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1
  have rotate0321 (h0 : R 0 3) (h1 : R 1 0) (h2 : R 2 1) (h3 : R 3 2) : Rotation R false := by
    refine ⟨![3, 0, 1, 2], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
  have rotate031 (h0 : R 0 3) (h1 : R 1 0) (h2 : R 3 1) : Rotation R false := by
    refine ⟨![3, 0, 2, 1], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  have rotate032 (h0 : R 0 3) (h1 : R 2 0) (h2 : R 3 2) : Rotation R false := by
    refine ⟨![3, 1, 0, 2], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  have rotate0312 (h0 : R 0 3) (h1 : R 1 2) (h2 : R 2 0) (h3 : R 3 1) : Rotation R false := by
    refine ⟨![3, 2, 0, 1], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
  rcases incoming0 with incoming0Edge | incoming0Edge
  · rcases out0 with out0Edge | out0Edge | out0Edge
    · exact rotate01 out0Edge incoming0Edge
    · rcases out2 with out2Edge | out2Edge | out2Edge
      · exact rotate02 out0Edge out2Edge
      · exact rotate021 out0Edge incoming0Edge out2Edge
      · exact rotate0231 out0Edge incoming0Edge out2Edge whole1
    · exact rotate031 out0Edge incoming0Edge whole1
  · rcases out0 with out0Edge | out0Edge | out0Edge
    · rcases out1 with out1Edge | out1Edge | out1Edge
      · exact rotate01 out0Edge out1Edge
      · exact rotate012 out0Edge out1Edge incoming0Edge
      · exact rotate0132 out0Edge out1Edge incoming0Edge whole2
    · exact rotate02 out0Edge incoming0Edge
    · exact rotate032 out0Edge incoming0Edge whole2

/-- Four-vertex cycle for two contested labels.
The cutter is 3, and label 0 must change hands. -/
theorem rotate_two (R : A → A → Prop)
    (out0 : R 0 1 ∨ R 0 2 ∨ R 0 3)
    (out1 : R 1 0 ∨ R 1 2 ∨ R 1 3)
    (out2 : R 2 0 ∨ R 2 1 ∨ R 2 3)
    (incoming0 : R 1 0 ∨ R 2 0) (incoming1 : R 0 1 ∨ R 2 1)
    (whole2 : R 3 2) : Rotation R true := by
  have rotate01 (h0 : R 0 1) (h1 : R 1 0) : Rotation R true := by
    refine ⟨![1, 0, 2, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1
  have rotate012 (h0 : R 0 1) (h1 : R 1 2) (h2 : R 2 0) : Rotation R true := by
    refine ⟨![1, 2, 0, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  have rotate0132 (h0 : R 0 1) (h1 : R 1 3) (h2 : R 2 0) (h3 : R 3 2) : Rotation R true := by
    refine ⟨![1, 3, 0, 2], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
  have rotate021 (h0 : R 0 2) (h1 : R 1 0) (h2 : R 2 1) : Rotation R true := by
    refine ⟨![2, 0, 1, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  have rotate02 (h0 : R 0 2) (h1 : R 2 0) : Rotation R true := by
    refine ⟨![2, 1, 0, 3], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1
  have rotate0321 (h0 : R 0 3) (h1 : R 1 0) (h2 : R 2 1) (h3 : R 3 2) : Rotation R true := by
    refine ⟨![3, 0, 1, 2], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2 | exact Or.inr h3
  have rotate032 (h0 : R 0 3) (h1 : R 2 0) (h2 : R 3 2) : Rotation R true := by
    refine ⟨![3, 1, 0, 2], by unfold ExistsUnique; decide +kernel, by decide, by decide, ?_⟩
    intro i
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr h0 | exact Or.inr h1 | exact Or.inr h2
  rcases incoming0 with incoming0Edge | incoming0Edge
  · rcases incoming1 with incoming1Edge | incoming1Edge
    · exact rotate01 incoming1Edge incoming0Edge
    · rcases out0 with out0Edge | out0Edge | out0Edge
      · exact rotate01 out0Edge incoming0Edge
      · exact rotate021 out0Edge incoming0Edge incoming1Edge
      · exact rotate0321 out0Edge incoming0Edge incoming1Edge whole2
  · rcases incoming1 with incoming1Edge | incoming1Edge
    · rcases out1 with out1Edge | out1Edge | out1Edge
      · exact rotate01 incoming1Edge out1Edge
      · exact rotate012 incoming1Edge out1Edge incoming0Edge
      · exact rotate0132 incoming1Edge out1Edge incoming0Edge whole2
    · rcases out0 with out0Edge | out0Edge | out0Edge
      · rcases out1 with out1Edge | out1Edge | out1Edge
        · exact rotate01 out0Edge out1Edge
        · exact rotate012 out0Edge out1Edge incoming0Edge
        · exact rotate0132 out0Edge out1Edge incoming0Edge whole2
      · exact rotate02 out0Edge incoming0Edge
      · exact rotate032 out0Edge incoming0Edge whole2

/-- If the effective supports are the top two marks, any supporter who is
not the owner accepts the returned suffix at least as much as any piece
except their own. If another suffix were above her threshold, she would
have the rightmost mark there, and would have received one of those two
suffixes. No unmarked piece exceeds her best unmarked piece. -/
theorem supporting_trimmer {v : A → ℝ} {target : ℝ} {p own : A}
    {contested wins : A → Prop}
    (supported : target ≤ v p)
    (wholes : ∀ k, ¬ contested k → v k ≤ target)
    (surplus : ∀ k, contested k → target < v k → wins k)
    (wins_award : ∀ k, wins k → contested own)
    (only_two : ∀ k, contested k → k ≠ p → ∀ l, contested l → l ≠ p → k = l)
    (external : own ≠ p) : ∀ k, k ≠ own → v k ≤ v p := by
  intro k hko
  by_cases kp : k = p
  · simp [kp]
  by_cases ck : contested k
  · by_contra! large
    have w := surplus k ck (lt_of_le_of_lt supported large)
    exact hko (only_two k ck kp own (wins_award k w) external)
  · exact (wholes k ck).trans supported

/-- Decreasing one's award to at least the strongest rival piece can
create at most the original gap over that rival. -/
theorem local_loss {v : A → ℝ} {own replacement rival : A} (gap : ℝ)
    (oldEF : ∀ j, v j ≤ v own)
    (best : rival ≠ own) (gap_eq : gap = v own - v rival)
    (move : replacement = own ∨ ∀ j, j ≠ own → v j ≤ v replacement) :
    ∀ j, v j ≤ v replacement + gap := by
  intro j
  have h := oldEF j
  rcases move with h' | h'
  · rw [h', gap_eq]
    linarith [oldEF rival]
  · have hr := h' rival best
    linarith

/-- The paper's four-rows, three-columns lemma, for actual nonnegative
envy margins. A nonmaximal row suffices independently in each column. -/
theorem payable_row (g : A → Fin 3 → ℝ) (nonneg : ∀ r i, 0 ≤ g r i) :
    ∃ r, ∀ i, g r i ≤ ∑ s ∈ (univ.erase r), g s i := by
  classical
  have mx (i : Fin 3) : ∃ b : A, ∀ t, g t i ≤ g b i := by
    obtain ⟨b, _, h⟩ := univ.exists_max_image (fun t : A => g t i) univ_nonempty
    exact ⟨b, fun t => h t (mem_univ t)⟩
  choose peak hpeak using mx
  have ns : ¬ Function.Surjective peak := by
    intro h
    have le := Fintype.card_le_of_surjective peak h
    simp at le
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨r, hr⟩ := ns
  refine ⟨r, fun i => (hpeak i r).trans ?_⟩
  exact single_le_sum (fun s _ => nonneg s i) (mem_erase.mpr ⟨hr i, mem_univ _⟩)

/-- After selecting one row, pay all its pairwise envies using the same
agent's unaltered margins in the other three rows. This conclusion compares
each observer with every rival after actual reassignment. -/
theorem compensated (v : A → A → A → ℝ) (p : A → A → A)
    (g : A → Fin 3 → ℝ) (nonneg : ∀ r i, 0 ≤ g r i)
    (reserve : ∀ r (i : Fin 3) j, i.castSucc ≠ j →
      v r i.castSucc j + g r i ≤ v r i.castSucc i.castSucc)
    (loss : ∀ r (i : Fin 3) j,
      v r i.castSucc (p r j) ≤ v r i.castSucc (p r i.castSucc) + g r i)
    (cutter : ∀ r j, v r 3 (p r j) ≤ v r 3 (p r 3))
    (cutter_old : ∀ r j, v r 3 j ≤ v r 3 3) :
    ∃ r, ∀ i j,
      (∑ s ∈ univ.erase r, v s i j) + v r i (p r j) ≤
      (∑ s ∈ univ.erase r, v s i i) + v r i (p r i) := by
  classical
  obtain ⟨r,pay⟩ := payable_row g nonneg
  refine ⟨r, fun i j => ?_⟩
  by_cases same : i = j
  · simp [same]
  by_cases c : i = 3
  · subst i
    exact add_le_add (sum_le_sum (fun s _ => cutter_old s j)) (cutter r j)
  · have hi : i.val < 3 := by fin_cases i <;> simp_all
    let u : Fin 3 := ⟨i.val,hi⟩
    have eq : u.castSucc = i := Fin.ext rfl
    have old : ∀ s, v s i j + g s u ≤ v s i i := by
      intro s
      simpa only [eq] using reserve s u j (by simpa only [eq] using same)
    have total := sum_le_sum (s := univ.erase r) (fun s _ => old s)
    rw [sum_add_distrib] at total
    have allocated := loss r u j
    rw [eq] at allocated
    linarith [pay u]

/-- Identify the true margins directly from the four value matrices and
select a paid row and a single permutation of its actual pieces. The other
partial recipient and the set of whole labels may vary by row. -/
theorem reallocate_four (v : A → A → A → ℝ) (whole : A → A → Prop)
    (ef : ∀ r i j, v r i j ≤ v r i i)
    (equal_whole : ∀ r j k, whole r k → v r 3 j ≤ v r 3 k)
    (row_rotation : ∀ r, ∃ p : A → A,
      (∀ j, ∃! i, p i = j) ∧ p 0 ≠ 0 ∧ whole r (p 3) ∧
      ∀ i, p i = i ∨ ∀ j, j ≠ i → v r i j ≤ v r i (p i)) :
    ∃ (r : A) (p : A → A), (∀ j, ∃! i, p i = j) ∧ p 0 ≠ 0 ∧ whole r (p 3) ∧
      ∀ i j, (∑ s ∈ univ.erase r, v s i j) + v r i (p j) ≤
        (∑ s ∈ univ.erase r, v s i i) + v r i (p i) := by
  classical
  choose p bij moves kept acceptable using row_rotation
  have best (r : A) (i : Fin 3) : ∃ j : A, j ≠ i.castSucc ∧
      ∀ k, k ≠ i.castSucc → v r i.castSucc k ≤ v r i.castSucc j := by
    have nonempty : ((univ : Finset A).erase i.castSucc).Nonempty := by
      obtain ⟨z,hz⟩ := exists_ne i.castSucc
      exact ⟨z,mem_erase.mpr ⟨hz,mem_univ _⟩⟩
    obtain ⟨j,hj,mx⟩ := (univ.erase i.castSucc).exists_max_image (v r i.castSucc) nonempty
    exact ⟨j,(mem_erase.mp hj).1, fun k hk => mx k (mem_erase.mpr ⟨hk,mem_univ k⟩)⟩
  choose rival diff mx using best
  let gap (r : A) (i : Fin 3) := v r i.castSucc i.castSucc - v r i.castSucc (rival r i)
  have pos (r : A) (i : Fin 3) : 0 ≤ gap r i := sub_nonneg.mpr (ef r _ _)
  have reserve (r : A) (i : Fin 3) (j : A) (h : i.castSucc ≠ j) :
      v r i.castSucc j + gap r i ≤ v r i.castSucc i.castSucc := by
    unfold gap
    linarith [mx r i j h.symm]
  have loss (r : A) (i : Fin 3) (j : A) :
      v r i.castSucc (p r j) ≤ v r i.castSucc (p r i.castSucc) + gap r i := by
    exact local_loss (gap r i) (ef r i.castSucc) (diff r i) rfl
      (acceptable r i.castSucc) (p r j)
  obtain ⟨r,h⟩ := compensated v p gap pos reserve loss
    (fun r j => equal_whole r _ _ (kept r)) (fun r j => ef r 3 j)
  exact ⟨r,p r,bij r,moves r,kept r,h⟩
end AzizMackenzie.FourCorrection
