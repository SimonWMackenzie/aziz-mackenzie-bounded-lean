import FourMarks
import FourAward
import FourShape
import Mathlib.Data.Prod.Lex

/-! Select a physical runner-up split from the three actual Cut replies.
All unrealized and equal-value cases are handled by the second-cut lemma.
The finite secondary order makes a coincident pair of physical marks sortable. -/
namespace AzizMackenzie.FourRunner
open Target Finset MeasureTheory
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table
abbrev Val := ℝ ×ₗ I

noncomputable def priority (rs : I → Physical.Result 4) (tie : Equiv.Perm I) (i : I) : Val :=
  toLex (FourMarks.pos (rs i),tie i)

noncomputable def maxMarker (s : Finset I) (v : I → Val) : I :=
  if h : s.Nonempty then Classical.choose (s.exists_max_image v h) else 0

private theorem maxMarker_mem (s : Finset I) (v : I → Val) (h : s.Nonempty) :
    maxMarker s v ∈ s := by
  rw [maxMarker,dif_pos h]
  exact (Classical.choose_spec (s.exists_max_image v h)).1

private theorem maxMarker_le (s : Finset I) (v : I → Val) (h : s.Nonempty)
    {i : I} (hi : i ∈ s) : v i ≤ v (maxMarker s v) := by
  rw [maxMarker,dif_pos h]
  exact (Classical.choose_spec (s.exists_max_image v h)).2 i hi

noncomputable def winner (s : Finset I) (rs : I → Physical.Result 4) (tie : Equiv.Perm I) :=
  maxMarker s (priority rs tie)

noncomputable def runner (s : Finset I) (rs : I → Physical.Result 4) (tie : Equiv.Perm I) :=
  maxMarker (s.erase (winner s rs tie)) (priority rs tie)

private theorem le_pos {rs : I → Physical.Result 4} {tie : Equiv.Perm I} {i j : I}
    (le : priority rs tie i ≤ priority rs tie j) :
    FourMarks.pos (rs i) ≤ FourMarks.pos (rs j) := by
  rcases Prod.Lex.toLex_le_toLex.mp le with h|⟨h,_⟩
  · exact h.le
  · exact h.le

theorem select (s : Finset I) (twice : 2 ≤ s.card)
    (rs : I → Physical.Result 4) (tie : Equiv.Perm I) :
    let w := winner s rs tie
    let r := runner s rs tie
    w ∈ s ∧ r ∈ s ∧ w ≠ r ∧ FourMarks.pos (rs r) ≤ FourMarks.pos (rs w) ∧
      ∀ i ∈ s, i ≠ w → FourMarks.pos (rs i) ≤ FourMarks.pos (rs r) := by
  have ne : s.Nonempty := card_pos.mp (by omega)
  have wm := maxMarker_mem s (priority rs tie) ne
  change winner s rs tie ∈ s at wm
  have remain : (s.erase (winner s rs tie)).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem wm]
    omega
  have rm := maxMarker_mem _ (priority rs tie) remain
  change runner s rs tie ∈ s.erase (winner s rs tie) at rm
  dsimp only
  refine ⟨wm,(mem_erase.mp rm).2,(mem_erase.mp rm).1.symm,
    le_pos (maxMarker_le _ _ ne (mem_erase.mp rm).2),?_⟩
  intro i hi neq
  exact le_pos (maxMarker_le _ _ remain (mem_erase.mpr ⟨neq,hi⟩))

/-- For a queried label, all contestants view the actual retained suffix
through the same physical position, including an empty suffix. -/
theorem suffix_contest (P : Profile 4) (role : Equiv.Perm A) (xs : Table)
    (t : I → ℝ) (s : Finset I) (twice : 2 ≤ s.card)
    (rs : I → Physical.Result 4) (tie : Equiv.Perm I)
    (exact : ∀ i ∈ s, Physical.amount (role i.castSucc) (rs i).right = t i)
    (physical : ∀ i ∈ s, ∀ j, Physical.amount j (rs i).right =
       SuffixCut.suffix P j xs (FourMarks.pos (rs i)))
    (skipped : ∀ i, i ∉ s → SuffixCut.suffix P (role i.castSucc) xs 0 ≤ t i)
    (lower : ∀ i ∈ s, 0 ≤ FourMarks.pos (rs i)) :
    let w := winner s rs tie
    let r := runner s rs tie
    let val := fun i : I => Physical.amount (role i.castSucc) (rs r).right
    w ≠ r ∧ t w ≤ val w ∧ val r = t r ∧ ∀ i, i ≠ w → val i ≤ t i := by
  let w := winner s rs tie
  let r := runner s rs tie
  obtain ⟨hw,hr,ne,ord,last⟩ := select s twice rs tie
  have prec (i : I) (hi : i ∈ s) :
      SuffixCut.suffix P (role i.castSucc) xs (FourMarks.pos (rs i)) = t i :=
    (physical i hi _).symm.trans (exact i hi)
  obtain ⟨a,b,c⟩ := FourShape.second_cut (fun i : I => SuffixCut.suffix P (role i.castSucc) xs)
    (fun i => SuffixCut.suffix_antitone P _ xs) t (fun i => FourMarks.pos (rs i)) (· ∈ s)
    w r 0 ord hw hr prec (fun i neq hi => last i hi neq) (lower r hr) skipped
  refine ⟨ne,?_,?_,?_⟩
  · exact a.trans_eq (physical r hr _).symm
  · exact (physical r hr _).trans b
  · intro i neq
    exact (physical r hr _).trans_le (c i neq)
end AzizMackenzie.FourRunner

