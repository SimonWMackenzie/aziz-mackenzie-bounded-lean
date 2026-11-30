import MainGap
import MainWitness

namespace AzizMackenzie.MainSchedule
open Target Physical ExtractionMarks MeasuredExits

/-- A bonus cannot request extraction again at a later gap-cleared pass. -/
def Locked (f full upper : ℝ) : Prop := ∀ r, 0≤r → r≤upper →
  (full ≤ f^2*r ∨ Real.sqrt f*r ≤ full) → f*r ≤ full

theorem Locked.shrink {f full hi lo : ℝ} (h : Locked f full hi) (le : lo≤hi) : Locked f full lo :=
  fun r nn rr gap => h r nn (rr.trans le) gap

theorem Locked.restored {f b e r : ℝ} (hf : 0<f) (small : f*(1+f)<1)
    (hf1 : f≤1) (he : 0≤r+e) (sig : f*r≤e) (le : e≤b) (nn : 0≤b) :
    Locked f b (r+e) := by
  intro u u0 bound clear
  have sq : f ≤ Real.sqrt f := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hf.le (sub_nonneg.mpr hf1)])
  apply (mul_le_mul_of_nonneg_right sq u0).trans
  apply Discrepancy.gap_cleanup_charges hf small he sig le nn (Real.sqrt_nonneg f) bound
  intro both
  exact clear.elim (fun small => both.1.not_ge small) (fun large => both.2.not_ge large)

/-- Accumulating these promises uses exactly one flag per nonowner bonus. -/
def Unused {N n} (base : Bases N n) (f : ℝ) (avail : Finset (Fin (tokenCount N n))) (R : Table n) :=
  ∀ k, k∉avail → Locked f (bonus base (label k)) (amount (label k).2.2 R)

theorem Unused.smaller {N n} {base : Bases N n} {f avail R S} (h : Unused base f avail R)
    (mono : ∀ i, amount i S ≤ amount i R) : Unused base f avail S :=
  fun k no => (h k no).shrink (mono _)

theorem Unused.fresh {N n} (base : Bases N n) {f avail R} (h : Unused base f avail R)
    (s : Fin N) (j i : Fin n) (nonowner : i≠j)
    (request : (familyJob base s j).bonus i < f*amount i R) (nn : 0≤amount i R)
    (clear : Clear f (fun i => amount i R) (familyJob base s j)) :
    code (s,j,i) nonowner.symm ∈ avail := by
  by_contra no
  have lock := h (code (s,j,i) nonowner.symm) no
  rw [label_code] at lock
  exact request.not_ge (lock _ nn le_rfl (clear i).2)

theorem Unused.record {N n} {base : Bases N n} {f avail R S} (h : Unused base f avail R)
    (mono : ∀ i, amount i S ≤ amount i R) (k : Fin (tokenCount N n))
    (new : Locked f (bonus base (label k)) (amount (label k).2.2 S)) : Unused base f (avail.erase k) S := by
  intro a absent
  by_cases eq : a=k
  · exact eq ▸ new
  · exact (h a (fun mem => absent (Finset.mem_erase.mpr ⟨eq,mem⟩))).shrink (mono _)

end AzizMackenzie.MainSchedule