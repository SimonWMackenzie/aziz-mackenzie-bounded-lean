import Mathlib

/-! Per-snapshot accounting for the GoLeft attachment proof. The prefix
function is the observer's value of the strips released up to a rank. The
target has rank `a`; a nonextractor can be represented by a rank beyond
the last available strip. All monetary quantities are values to the
observer. -/

namespace AzizMackenzie.GoLeftReserve

def exposure (E : ℕ → ℝ) (d : ℝ) (g a : ℕ) : ℝ :=
  max (E (min g a) - d) 0

def buffer (E : ℕ → ℝ) (d : ℝ) (g a : ℕ) : ℝ :=
  if a < g then max (d - E g) 0 else 0

def liability (E : ℕ → ℝ) (d : ℝ) (g a : ℕ) : ℝ :=
  exposure E d g a + buffer E d g a

theorem exposure_nonneg (E : ℕ → ℝ) (d : ℝ) (g a : ℕ) :
    0 ≤ exposure E d g a := le_max_right _ _

theorem buffer_nonneg (E : ℕ → ℝ) (d : ℝ) (g a : ℕ) :
    0 ≤ buffer E d g a := by
  unfold buffer
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem liability_nonneg (E : ℕ → ℝ) (d : ℝ) (g a : ℕ) :
    0 ≤ liability E d g a :=
  add_nonneg (exposure_nonneg ..) (buffer_nonneg ..)

theorem at_launch (E : ℕ → ℝ) (d : ℝ) (a : ℕ) (h : E 0 ≤ d) :
    liability E d 0 a = 0 := by
  simp [liability, exposure, buffer, max_eq_right (sub_nonpos.mpr h)]

/-- If both agents already have access to the family, releasing the next
strip leaves this charge unchanged. The target may be the current holder. -/
theorem past_past (E : ℕ → ℝ) (d : ℝ) {g a : ℕ} (hE : Monotone E)
    (hi : d ≤ E g) (ha : a ≤ g) :
    liability E d (g+1) a = liability E d g a := by
  have hstep : E g ≤ E (g+1) := hE (Nat.le_succ g)
  have hag : a < g+1 := by omega
  have nextZero : max (d - E (g+1)) 0 = 0 := max_eq_right (by linarith)
  have nowZero : max (d - E g) 0 = 0 := max_eq_right (by linarith)
  simp [liability, exposure, buffer, min_eq_right ha, min_eq_right hag.le,
    hag, nextZero, nowZero]

/-- The observer already has access, while the target could receive the
additional strip in a later exchange. -/
theorem past_future (E : ℕ → ℝ) (d : ℝ) {g a : ℕ} (hE : Monotone E)
    (hi : d ≤ E g) (ha : g < a) :
    liability E d (g+1) a = liability E d g a + (E (g+1)-E g) := by
  have hstep : E g ≤ E (g+1) := hE (Nat.le_succ g)
  have hga : g+1 ≤ a := by omega
  have hag : ¬a<g := by omega
  have hag' : ¬a<g+1 := by omega
  simp only [liability, exposure, buffer, min_eq_left ha.le, min_eq_left hga,
    if_neg hag, if_neg hag', add_zero,
    max_eq_left (sub_nonneg.mpr hi), max_eq_left (sub_nonneg.mpr (hi.trans hstep))]
  ring

/-- Both agents are still waiting for their cutoffs. -/
theorem future_future (E : ℕ → ℝ) (d : ℝ) {g a : ℕ} (hE : Monotone E)
    (hi : E (g+1) ≤ d) (ha : g < a) :
    liability E d g a = 0 ∧ liability E d (g+1) a = 0 := by
  have hstep : E g ≤ E (g+1) := hE (Nat.le_succ g)
  have hga : g+1 ≤ a := by omega
  have hag : ¬a<g := by omega
  have hag' : ¬a<g+1 := by omega
  simp [liability, exposure, buffer, min_eq_left ha.le, min_eq_left hga,
    hag, hag', max_eq_right (sub_nonpos.mpr (hstep.trans hi)), max_eq_right (sub_nonpos.mpr hi)]

/-- An earlier target's old reserve pays for the released strip and the
remaining reserve falls by exactly its value. -/
theorem future_past (E : ℕ → ℝ) (d : ℝ) {g a : ℕ} (hE : Monotone E)
    (hi : E (g+1) ≤ d) (ha : a < g) :
    liability E d (g+1) a = liability E d g a - (E (g+1)-E g) ∧
      E (g+1)-E g ≤ buffer E d g a := by
  have hstep : E g ≤ E (g+1) := hE (Nat.le_succ g)
  have hag : a < g+1 := by omega
  have hlow : E a ≤ d := ((hE ha.le).trans hstep).trans hi
  simp only [liability, exposure, buffer, min_eq_right ha.le, min_eq_right hag.le,
    max_eq_right (sub_nonpos.mpr hlow), max_eq_left (sub_nonneg.mpr hi),
    max_eq_left (sub_nonneg.mpr (hstep.trans hi)), if_pos ha, if_pos hag, zero_add]
  constructor <;> linarith

/-- For the current holder the new reserve is its full remaining deficit
after releasing this strip. -/
theorem future_holder (E : ℕ → ℝ) (d : ℝ) {g : ℕ} (hE : Monotone E)
    (hi : E (g+1) ≤ d) :
    liability E d g g = 0 ∧ liability E d (g+1) g = d-E (g+1) := by
  have hstep : E g ≤ E (g+1) := hE (Nat.le_succ g)
  simp [liability, buffer, exposure, max_eq_left (sub_nonneg.mpr hi),
    max_eq_right (sub_nonpos.mpr (hstep.trans hi))]

/-- A former holder and a nonextracting observer at separation retain
any margin that exceeds the entire released prefix. -/
theorem terminal_margin (E : ℕ → ℝ) (d s : ℝ) {g a : ℕ}
    (ha : a < g) (hs : E g + s ≤ d) : s ≤ buffer E d g a := by
  simp only [buffer, if_pos ha]
  exact (show s ≤ d-E g by linarith).trans (le_max_left _ _)

/-- When a snapshot leaves, the real gap on the target's actual family pays
its booked exposure. The reserves in *all* families, and any positive actual
gap on the occupied family, can therefore be carried into the next phase.
The ending rank t can be smaller than the current release level. -/
theorem freeze_credit {K : Type*} (s : Finset K) {k : K} (hk : k ∈ s)
    (E : K → ℕ → ℝ) (d : K → ℝ) (g a : K → ℕ)
    (hE : Monotone (E k)) {t : ℕ} (ht : t ≤ min (g k) (a k)) :
    (∑ c ∈ s, buffer (E c) (d c) (g c) (a c)) + max (d k - E k t) 0 ≤
      (d k - E k t) + ∑ c ∈ s, liability (E c) (d c) (g c) (a c) := by
  classical
  have hsum : exposure (E k) (d k) (g k) (a k) ≤
      ∑ c ∈ s, exposure (E c) (d c) (g c) (a c) :=
    Finset.single_le_sum (f := fun c => exposure (E c) (d c) (g c) (a c))
      (fun c _ => exposure_nonneg ..) hk
  have hnonneg : 0 ≤ ∑ c ∈ s, exposure (E c) (d c) (g c) (a c) :=
    Finset.sum_nonneg fun c _ => exposure_nonneg ..
  have hpos : E k t - d k ≤ ∑ c ∈ s, exposure (E c) (d c) (g c) (a c) :=
    (sub_le_sub_right (hE ht) _).trans ((le_max_left _ _).trans hsum)
  have hmax : max (d k - E k t) 0 ≤ (d k-E k t) +
      ∑ c ∈ s, exposure (E c) (d c) (g c) (a c) := max_le (by linarith) (by linarith)
  simp only [liability, Finset.sum_add_distrib]
  linarith

end AzizMackenzie.GoLeftReserve
