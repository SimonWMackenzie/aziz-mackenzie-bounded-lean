import QueryPost
import SubCoreProgram
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace AzizMackenzie.ConnectedLengths
open Target QueryPost MeasureTheory Set
variable {n : ℕ}

noncomputable def lengthMeasure : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

theorem length_value (a b : Point) (ab : a ≤ b) : value lengthMeasure a b = b.val - a.val := by
  have subset : Icc a.val b.val ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc a.property.1 b.property.2
  rw [value,lengthMeasure,measureReal_restrict_apply measurableSet_Icc,inter_eq_left.mpr subset,
    Real.volume_real_Icc_of_le ab]

noncomputable def mixed (p : Profile n) (empty : Fin n → Bool) : Profile n where
  μ i := if empty i then lengthMeasure else p.μ i
  finite i := by
    split
    · unfold lengthMeasure
      infer_instance
    · exact p.finite i
  atomless i := by
    split
    · unfold lengthMeasure
      infer_instance
    · exact p.atomless i

noncomputable def localCut (a : Point) (t : ℝ) : Point :=
  if h : a.val+t ∈ Physical.UnitCake then ⟨a.val+t,h⟩ else a

theorem unique_length_answer (a : Point) (t : ℝ) (x : Point) (h : Answers lengthMeasure a t x) :
    localCut a t = x := by
  have left := h.1
  have eq : x.val = a.val+t := by have val := h.2; rw [length_value _ _ left] at val; linarith
  have inCake : a.val+t ∈ Physical.UnitCake := eq ▸ x.property
  apply Subtype.ext
  simpa [localCut,inCake] using eq.symm

/-- Eliminate every query to an agent using the public length convention.
All decisions consult only the measured zero-total flags and public coordinates. -/
noncomputable def simulate (empty : Fin n → Bool) : {k : ℕ} → Program n k → Program n k
  | _, .done a => .done a
  | _, .eval i a b f => if empty i then SubCoreMachine.spare (Nat.le_succ _) (simulate empty (f (b.val-a.val)))
      else .eval i a b fun v => simulate empty (f v)
  | _, .cut i a t f => if empty i then SubCoreMachine.spare (Nat.le_succ _) (simulate empty (f (localCut a t)))
      else .cut i a t fun x => simulate empty (f x)

private theorem spare_ok_any (Q : Terminal) (v : Profile n) {j k} (le : j ≤ k) (s : Program n j)
    (h : Accepts Q v s) : Accepts Q v (SubCoreMachine.spare le s) := by
  have lift (m) {j} (x : Program n j) (ok : Accepts Q v x) : Accepts Q v (CompileTrim.liftBy m x) := by
    induction x with
    | done => exact ok
    | eval i a b next ih => exact ⟨ok.1,ih _ ok.2⟩
    | cut i a t next ih => exact ⟨ok.1,fun y hy => ih _ (ok.2 y hy)⟩
  have changeSize {j k : ℕ} (e : j=k) (x : Program n j) (valid : Accepts Q v x) :
      Accepts Q v (cast (congrArg (Program n) e) x) := by cases e; exact valid
  exact changeSize (Nat.sub_add_cancel le) _ (lift _ _ h)

theorem simulate_ok (Q : Terminal) (p : Profile n) (empty : Fin n → Bool) {k} (s : Program n k)
    (h : Accepts Q (mixed p empty) s) : Accepts Q p (simulate empty s) := by
  induction s with
  | done => exact h
  | eval i a b f ih =>
    have ab := h.1
    have read := h.2
    cases e : empty i with
    | false =>
      simp only [simulate,e,Bool.false_eq_true,if_false]
      exact ⟨ab,ih _ (by simpa [mixed,e] using read)⟩
    | true =>
      simp only [simulate,e,Bool.true_eq,if_true]
      apply spare_ok_any
      apply ih
      simpa [mixed,e,length_value a b ab] using read
  | cut i a t f ih =>
    cases e : empty i with
    | false =>
      simp only [simulate,e,Bool.false_eq_true,if_false]
      exact ⟨by simpa [mixed,e] using h.1,fun x hx => ih _ (h.2 x (by simpa [mixed,e] using hx))⟩
    | true =>
      simp only [simulate,e,Bool.true_eq,if_true]
      apply spare_ok_any
      obtain ⟨x,answer⟩ := h.1
      have raw : Answers lengthMeasure a t x := by simpa [mixed,e] using answer
      rw [unique_length_answer a t x raw]
      exact ih x (h.2 x answer)

end AzizMackenzie.ConnectedLengths

