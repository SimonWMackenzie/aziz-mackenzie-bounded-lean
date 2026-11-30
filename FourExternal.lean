import FourSelect
import FourRotation

/-! Directly instantiate the acceptable-move graph for the four bundles
returned by the actual query-based award. Indices are the four roles in
this call; role 3 is the cutter. -/
namespace AzizMackenzie.FourExternal
open FourRoundQueries FourSnapshot FourCoordinates FourSelect FourSupport
abbrev A := Fin 4
abbrev I := Fin 3

noncomputable def values (x : Data) (i j : A) := x.v i (allocate x j)
def full (x : Data) (j : A) := FourDecision.full (kind x.shape) (allocate x j)

theorem whole_label (x : Data) (k : A) (pattern : FourShape.Valid x.ranks x.shape)
    (whole : FourDecision.full (kind x.shape) k) : labels x.shape k ∈ wholes x.shape := by
  cases s : x.shape with
  | direct => simp [wholes]
  | single a =>
    apply single_whole
    simpa [s,kind,FourDecision.full] using whole
  | double a b =>
    have ne : a ≠ b := by rw [s] at pattern; exact pattern.1
    have which : k = 2 ∨ k = 3 := by simpa [s,kind,FourDecision.full] using whole
    rcases which with rfl|rfl <;> exact double_whole a b _ ne (by decide) (by decide)

theorem cutter_has_whole (P : Target.Profile 4) (x : Data) (h : x.Realized P) :
    full x 3 := (allocation_ok P x h).2.1

theorem have_other_whole (P : Target.Profile 4) (x : Data) (h : x.Realized P) :
    ∃ i, i ≠ 3 ∧ full x i := by
  obtain ⟨p2,h2,_⟩ := (allocation_ok P x h).1 2
  obtain ⟨p3,h3,_⟩ := (allocation_ok P x h).1 3
  have w (j : A) (eq : allocate x j = 2 ∨ allocate x j = 3) : full x j := by
    unfold full
    cases x.shape <;> rcases eq with eq|eq <;> simp [kind,FourDecision.full,eq]
  by_cases e : p2 = 3
  · refine ⟨p3,?_,w _ (Or.inr h3)⟩
    intro e'
    rw [e] at h2
    rw [e',h2] at h3
    contradiction
  · exact ⟨p2,e,w _ (Or.inl h2)⟩

theorem cutter_pref (P : Target.Profile 4) (x : Data) (h : x.Realized P)
    (k : A) (hk : full x k) (j : A) : values x 3 j ≤ values x 3 k :=
  x.cutter_whole P h _ _ (whole_label x _ h.pattern hk)

theorem original_ef (P : Target.Profile 4) (x : Data) (h : x.Realized P) (i j : A) :
    values x i j ≤ values x i i := (allocation_ok P x h).2.2.2 i _

private theorem rival_input (x : Data) (i : I) (k : A)
    (h : labels x.shape k ∈ wholes x.shape) : x.v i.castSucc k ≤ x.t i :=
  (x.best_whole _ _ h).trans_eq (x.own_whole _)

theorem incoming (P : Target.Profile 4) (x : Data) (h : x.Realized P)
    (owner : A) (notWhole : ¬ full x owner) :
    ∃ i, i ≠ 3 ∧ i ≠ owner ∧ Accept (values x) i owner := by
  have ok := allocation_ok P x h
  apply FourRotation.incoming_from_trimmer x.v (allocate x) ok.1 owner (allocate x owner) rfl
  cases e : x.shape with
  | direct => simp [full,e,kind,FourDecision.full] at notWhole
  | single a =>
    have label : allocate x owner = 0 := by
      by_contra ne
      exact notWhole (by simpa [full,e,kind,FourDecision.full] using ne)
    rw [label]
    let c := x.contest P h 0 a 0 (by simp [e,slot]) (by rw [e,single_zero])
    exact FourSupport.one x.v x.t (allocate x) ok.1 c (fun i k hk =>
      rival_input x _ _ (by rw [e]; exact single_whole a k hk))
  | double a b =>
    have shape := h.pattern
    rw [e] at shape
    have ne : a ≠ b := shape.1
    let c := x.contest P h 0 a 0 (by simp [e,slot]) (by rw [e,double_zero a b ne])
    let d := x.contest P h 1 b 1 (by simp [e,slot]) (by rw [e,double_one])
    have represented {k : A} (small : ¬ FourDecision.full .two k) : k = 0 ∨ k = 1 := by
      fin_cases k <;> simp_all [FourDecision.full]
    have cw := ok.2.2.1 c.winner (by simp [watched,e,c,Data.contest])
    have dw := ok.2.2.1 d.winner (by simp [watched,e,d,Data.contest])
    have hc : allocate x c.winner.castSucc = 0 ∨ allocate x c.winner.castSucc = 1 :=
      represented (by simpa [kind,e] using cw)
    have hd : allocate x d.winner.castSucc = 0 ∨ allocate x d.winner.castSucc = 1 :=
      represented (by simpa [kind,e] using dw)
    have both := FourSupport.two x.v x.t (allocate x) ok.1 c d
      (fun i k n0 n1 => rival_input x _ _ (by rw [e]; exact double_whole _ _ _ ne n0 n1)) hc hd
    have lab := represented (k := allocate x owner) (by simpa [full,kind,e] using notWhole)
    rcases lab with eq|eq <;> rw [eq]
    · exact both.1
    · exact both.2
end AzizMackenzie.FourExternal

