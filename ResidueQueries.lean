import ResidueMass
import CompileTrim

/-! Simulation of a physical prefix on an ordered residue. A cumulative
evaluation or a cumulative cut consults the cached sums and makes at most one
ordinary query, whichever component contains the endpoint. -/
namespace AzizMackenzie.ResidueLift
open Set MeasureTheory Target Selfridge

private def pad {n k : ℕ} (p : Program n k) : Program n (k+1) :=
  (Nat.add_comm 1 k) ▸ CompileTrim.liftBy 1 p

private theorem transport_ok {n j k} (v : Profile n) (h : j = k) (p : Program n j) :
    Verified v p → Verified v (h ▸ p) := by cases h; exact id

private theorem pad_ok {n k} (v : Profile n) (p : Program n k) (h : Verified v p) :
    Verified v (pad p) :=
  transport_ok _ _ _ (CompileTrim.liftBy_ok _ _ _ h)

noncomputable def readPrefix {n k} (i : Fin n) (x : Point) :
    List (Row n) → (ℝ → Program n k) → Program n (k+1)
  | [], next => pad (next 0)
  | r::rs, next =>
    if x ≤ r.a then pad (next 0)
    else if r.b ≤ x then readPrefix i x rs (fun z => next (r.cached i + z))
    else .eval i r.a x next

theorem prefix_ok {n k} (v : Profile n) (i : Fin n) (x : Point) (rs : List (Row n))
    (valid : Sound v rs) (next : ℝ → Program n k) (goal : Verified v (next (massTo v i rs x))) :
    Verified v (readPrefix i x rs next) := by
  induction rs generalizing next with
  | nil =>
    rw [massTo_nil] at goal
    exact pad_ok _ _ goal
  | cons r rs ih =>
    by_cases ha : x ≤ r.a
    · rw [readPrefix, if_pos ha]
      rw [massTo_before v i valid ha] at goal
      exact pad_ok _ _ goal
    · rw [readPrefix, if_neg ha]
      by_cases hb : r.b ≤ x
      · rw [if_pos hb]
        apply ih valid.tail
        rwa [massTo_after v i valid hb] at goal
      · rw [if_neg hb]
        have ax : r.a ≤ x := le_of_not_ge ha
        rw [massTo_inside v i valid ax (lt_of_not_ge hb)] at goal
        exact ⟨ax, goal⟩

private theorem tail_zero {n} (v : Profile n) (i : Fin n) {r : Row n} (rs)
    (h : Sound v (r::rs)) (x : Point) (le : x ≤ r.b) : massTo v i rs x = 0 := by
  cases rs with
  | nil => exact massTo_nil _ _ _
  | cons q qs =>
    have sep := (List.pairwise_cons.mp h.ordered).1 q (by simp)
    exact massTo_before _ _ h.tail (le.trans sep)

private theorem mid_value {n} (v : Profile n) (i : Fin n) {r : Row n} {rs}
    (h : Sound v (r::rs)) {y : Point} (ha : r.a ≤ y) (hb : y ≤ r.b) :
    massTo v i (r::rs) y = (r.toBlock.left y).mass (v.μ i) := by
  letI := v.atomless i
  by_cases lt : y < r.b
  · rw [massTo_inside v i h ha lt, Block.mass_eq_value]
    rfl
  · have eq : y = r.b := le_antisymm hb (le_of_not_gt lt)
    subst y
    rw [massTo_after v i h le_rfl, tail_zero v i _ h _ le_rfl, add_zero,
      h.cache r (by simp), Block.mass_eq_value, Block.mass_eq_value]
    rfl

/-- Locate a positive absolute target by subtracting full cached components.
When a physical reply lies beyond a component's right endpoint on a plateau,
the established bounded-cut primitive clips that reply. -/
noncomputable def locate {n k} (i : Fin n) :
    List (Row n) → ℝ → (Point → Program n k) → Program n (k+1)
  | [], _, next => pad (next finish)
  | r::rs, t, next => if t ≤ r.cached i then boundedCut i r.toBlock t next
      else locate i rs (t - r.cached i) next

theorem locate_ok {n k} (v : Profile n) (i : Fin n) (rs : List (Row n)) (valid : Sound v rs)
    (t : ℝ) (pos : 0 < t) (fits : t ≤ massTo v i rs finish) (next : Point → Program n k)
    (done : ∀ y, massTo v i rs y = t → Verified v (next y)) :
    Verified v (locate i rs t next) := by
  induction rs generalizing t with
  | nil => rw [massTo_nil] at fits; linarith
  | cons r rs ih =>
    by_cases le : t ≤ r.cached i
    · rw [locate, if_pos le]
      apply boundedCut_ok v i r.toBlock t next (valid.legal r (by simp)) pos.le
      · rwa [← valid.cache r (by simp)]
      · intro y ha hb target
        exact done y ((mid_value _ _ valid ha hb).trans target)
    · rw [locate, if_neg le]
      have fin : r.b ≤ finish := r.b.property.2
      rw [massTo_after v i valid fin] at fits
      have pt : 0 < t - r.cached i := sub_pos.mpr (lt_of_not_ge le)
      apply ih valid.tail _ pt (by linarith)
      intro y hy
      have after : r.b ≤ y := by
        by_contra! before
        have hz := tail_zero v i rs valid y before.le
        linarith
      apply done
      rw [massTo_after v i valid after, hy]
      ring

end AzizMackenzie.ResidueLift

