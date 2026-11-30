import FourExternal
import FourInventory

/-! The half-residue bound used by a fixed cutter comes from the actual
runner-up prefixes. At most two can have positive cutter mass. -/
namespace AzizMackenzie.FourGaps
open FourSnapshot FourRoundQueries FourSelect FourExternal FourInventory
open scoped BigOperators
abbrev A := Fin 4

noncomputable def loss (x : Data) (j : A) := values x 3 3 - values x 3 j
noncomputable def rest (x : Data) := Physical.amount (x.role 3) (residue x)

theorem loss_pos (P : Target.Profile 4) (x : Data) (h : x.Realized P) (j : A) :
    0 ≤ loss x j := sub_nonneg.mpr (original_ef P x h 3 j)
theorem at_whole (P : Target.Profile 4) (x : Data) (h : x.Realized P) (j : A) (w : full x j) :
    loss x j = 0 := sub_eq_zero.mpr (le_antisymm (cutter_pref P x h j w 3) (original_ef P x h 3 j))

theorem sum_losses (P : Target.Profile 4) (x : Data) (h : x.Realized P) :
    ∑ j : A, loss x j = rest x := by
  classical
  let m := x.role 3
  let e := x.role.trans (Equiv.ofBijective (original x) (original_bij P x h))
  let left := fun a : A => Physical.amount m (x.cut a).left
  let right := fun a : A => Physical.amount m (x.cut a).right
  let quarter := FourCoordinates.full x.role x.grid 3 0
  have cutterQuarter : values x 3 3 = quarter := by
    calc
      values x 3 3 = FourCoordinates.full x.role x.grid 3
          (FourCoordinates.labels x.shape (allocate x 3)) :=
        FourCoordinates.whole_value _ _ _ _ _ _ _ _
          (whole_label x _ h.pattern (cutter_has_whole P x h))
      _ = quarter := h.grid_equal _ _
  have row (j : A) : right (e j) = values x 3 j := by
    simp [right,e,original,values,Data.v,FourCoordinates.valued,m]
  have every (a : A) : left a + right a = quarter := by
    obtain ⟨_,_,c⟩ := cut_ok P x h a
    exact (c.conserve m).trans (h.grid_equal _ _)
  have eq (j : A) : loss x j = left (e j) := by
    rw [loss,cutterQuarter,←row]
    linarith [every (e j)]
  have total : ∑ a : A, left a = rest x := by
    simp [Fin.sum_univ_four,rest,residue,left,m,FourSets.append_masses,
      Physical.amount,List.finRange_succ,add_assoc]
  simpa only [eq,e.sum_comp left] using total

theorem rest_nonneg (P : Target.Profile 4) (x : Data) (h : x.Realized P) : 0 ≤ rest x := by
  rw [←sum_losses P x h]
  exact Finset.sum_nonneg (fun j _ => loss_pos P x h j)

noncomputable def significant (x : Data) : A :=
  FourShape.best (fun j => (toLex (loss x j,j) : ℝ ×ₗ A)) Finset.univ Finset.univ_nonempty

theorem greatest (x : Data) (j : A) : loss x j ≤ loss x (significant x) := by
  let v := fun j : A => (toLex (loss x j,j) : ℝ ×ₗ A)
  have inj : Function.Injective v := fun _ _ a => congrArg (fun z : ℝ ×ₗ A => (ofLex z).2) a
  by_cases eq : j = significant x
  · rw [eq]
  · have cmp := FourShape.best_strict v inj Finset.univ Finset.univ_nonempty (Finset.mem_univ j) eq
    rcases Prod.Lex.toLex_lt_toLex.mp cmp with lt|⟨e,_⟩
    · exact lt.le
    · exact e.le

theorem significant_half (P : Target.Profile 4) (x : Data) (h : x.Realized P) :
    rest x ≤ 2*loss x (significant x) := by
  obtain ⟨i,ne,wh⟩ := have_other_whole P x h
  have zero := at_whole P x h i wh
  have cutter := at_whole P x h 3 (cutter_has_whole P x h)
  rw [←sum_losses P x h,Fin.sum_univ_four]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
  rcases cases with rfl|rfl|rfl <;> linarith [greatest x 0,greatest x 1,greatest x 2]

theorem significant_partial (P : Target.Profile 4) (x : Data) (h : x.Realized P)
    (positive : 0 < rest x) : significant x ≠ 3 ∧ ¬full x (significant x) := by
  have amount := significant_half P x h
  have part : ¬full x (significant x) := by
    intro w
    rw [at_whole P x h _ w] at amount
    linarith
  exact ⟨fun eq => part (eq ▸ cutter_has_whole P x h),part⟩

theorem contract (P : Target.Profile 4) (x : Data) (h : x.Realized P) (input : ℝ)
    (quarter : values x 3 3 = input/4) : 2*rest x ≤ input := by
  have bound : 0 ≤ values x 3 (significant x) := by
    have v := award_valid P x h (x.role (significant x))
    have order := award_sorted P x h (x.role (significant x))
    have actual := FourSets.same_mass P (x.role 3) _ v order
    have nn : 0 ≤ Physical.amount (x.role 3) (physicalAward x (x.role (significant x))) := by
      rw [actual]
      exact MeasureTheory.measureReal_nonneg
    simpa [values,Data.v,FourCoordinates.valued,physicalAward] using nn
  have half := significant_half P x h
  unfold loss at half
  linarith

end AzizMackenzie.FourGaps


