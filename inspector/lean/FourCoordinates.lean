import FourCrop

/-! Coordinates for the historical award rule. The physical grid labels
remain intact. These permutations only move the contested label(s) into
the first one or two coordinates that the finite award lemmas use. -/
namespace AzizMackenzie.FourCoordinates
open Target FourRoundQueries
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Shape := FourShape.Shape
abbrev Table := FourMarks.Table

def labels : Shape → Equiv.Perm A
  | .direct => Equiv.refl _
  | .single a => Equiv.swap 0 a
  | .double a b => let e := Equiv.swap 0 a
                   (Equiv.swap 1 (e.symm b)).trans e

theorem single_zero (a : A) : labels (.single a) 0 = a := Equiv.swap_apply_left ..
theorem double_zero (a b : A) (ne : a ≠ b) : labels (.double a b) 0 = a := by
  let e := Equiv.swap 0 a
  have e0 : e 0 = a := Equiv.swap_apply_left ..
  have diff : (0:A) ≠ e.symm b := by
    intro h
    apply ne
    rw [←e0,h,e.apply_symm_apply]
  change e (Equiv.swap 1 (e.symm b) 0) = a
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) diff,e0]
theorem double_one (a b : A) : labels (.double a b) 1 = b := by
  simp [labels]

theorem single_whole (a j : A) (h : j ≠ 0) : labels (.single a) j ∈ wholes (.single a) := by
  apply Finset.mem_erase.mpr
  exact ⟨fun eq => h ((labels (.single a)).injective (eq.trans (single_zero a).symm)),
    Finset.mem_univ _⟩

theorem double_whole (a b j : A) (ne : a ≠ b) (h0 : j ≠ 0) (h1 : j ≠ 1) :
    labels (.double a b) j ∈ wholes (.double a b) := by
  apply Finset.mem_erase.mpr
  refine ⟨fun eq => h1 ((labels _).injective (eq.trans (double_one a b).symm)),?_⟩
  exact Finset.mem_erase.mpr ⟨fun eq => h0 ((labels _).injective (eq.trans (double_zero a b ne).symm)),
    Finset.mem_univ _⟩

noncomputable def full (role : Equiv.Perm A) (ls : List Table) (i a : A) : ℝ :=
  Physical.amount (role i) (block ls a)

noncomputable def valued (role : Equiv.Perm A) (cut : A → Physical.Result 4)
    (s : Shape) (i j : A) : ℝ := Physical.amount (role i) (cut (labels s j)).right

/-- Every other whole is below the symbolic fallback, hence no higher in
raw value. The fallback is itself a whole label. -/
theorem fallback_best (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (ls : List Table)
    (s : Shape) (i : I) (k : A) (whole : k ∈ wholes s) :
    full role ls i.castSucc k ≤ full role ls i.castSucc (fallback s (score role tie ls) i) := by
  let f := fallback s (score role tie ls) i
  by_cases eq : k = f
  · exact eq ▸ le_rfl
  · have cmp := FourShape.best_strict _ (score_injective role tie ls i) _ _ whole eq
    rcases Prod.Lex.toLex_lt_toLex.mp cmp with h|⟨h,_⟩
    · exact h.le
    · exact h.le

theorem whole_value (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (ls : List Table) (s : Shape)
    (rs : List (Physical.Result 4)) (i j : A) (h : labels s j ∈ wholes s) :
    valued role (FourCrop.crop ls s (score role tie ls) order rs) s i j =
       full role ls i (labels s j) := by
  unfold valued
  rw [FourCrop.whole_crop _ _ _ _ _ _ h]
  rfl

/-- Express each physical fallback in the temporary coordinates of the
award procedure. -/
noncomputable def choice (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (ls : List Table)
    (s : Shape) (i : I) : A :=
  (labels s).symm (fallback s (score role tie ls) i)

theorem choice_whole (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (ls : List Table)
    (s : Shape) (i : I) : labels s (choice role tie ls s i) ∈ wholes s := by
  simp only [choice,Equiv.apply_symm_apply]
  exact FourShape.best_mem _ _ _

theorem choice_value (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (ls : List Table) (s : Shape)
    (rs : List (Physical.Result 4)) (i : I) :
    valued role (FourCrop.crop ls s (score role tie ls) order rs) s i.castSucc
      (choice role tie ls s i) =
      full role ls i.castSucc (fallback s (score role tie ls) i) := by
  rw [whole_value _ _ _ _ _ _ _ _ (choice_whole _ _ _ _ _)]
  simp [choice]

theorem greatest_whole (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (ls : List Table) (s : Shape)
    (rs : List (Physical.Result 4)) (i : I) (j : A) (h : labels s j ∈ wholes s) :
    valued role (FourCrop.crop ls s (score role tie ls) order rs) s i.castSucc j ≤
     valued role (FourCrop.crop ls s (score role tie ls) order rs) s i.castSucc
       (choice role tie ls s i) := by
  rw [whole_value _ _ _ _ _ _ _ _ h,choice_value]
  exact fallback_best _ _ _ _ _ _ h
end AzizMackenzie.FourCoordinates

