import MainGapLog
import MainDispute

namespace AzizMackenzie.MainSchedule
open Target Physical Main ResidueLift ExtractionMarks MeasuredExits Set MeasureTheory

private theorem height_ge (c b k : ℕ) : b ≤ height c b k := by rw [height_eq]; omega

noncomputable def gapLoop {n N c b} (core : Core n c) (base : Bases N n) (f : ℝ)
    (next : Frame n → Program n b) : (fuel : ℕ) → Frame n → Program n (height c b fuel)
  | 0, x => next x
  | fuel+1, x =>
    match gapPick f base x.remaining with
    | none => embedBudget (height_ge _ _ _) (next x)
    | some t => core.ask t.2.2 x.remaining (fun out => gapLoop core base f next fuel (x.coreStep out))

/-- The zero-fuel branch cannot be reached. Each chosen nonowner bonus can
be charged at most 2B single Core calls, even if its selections interleave. -/
theorem gapLoop_ok {n N c b} (hn : 2<n) (v : Profile n) (core : Core n c) (truth : Honest v core)
    (base : Bases N n) (B : ℕ) (hB : 0<B) (next : Frame n → Program n b)
    (fuel spent : ℕ) (enough : tokenCount N n*(2*B) < spent+fuel) (x : Frame n) {W}
    (ok : Good v W x.toState) (log : Journal base (1-2/(n:ℝ)) B spent x.remaining)
    (post : ∀ y, Good v W y.toState → gapPick ((1-2/(n:ℝ))^B) base y.remaining = none →
      (∀ i, amount i y.remaining ≤ amount i x.remaining) → Trail v x y → Verified v (next y)) :
    Verified v (gapLoop core base ((1-2/(n:ℝ))^B) next fuel x) := by
  have npos : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have rate : (0:ℝ)< 1-2/(n:ℝ) := by
    rw [sub_pos,div_lt_iff₀ npos]; simpa using (show (2:ℝ)<n by exact_mod_cast hn)
  have upper : 1-2/(n:ℝ)≤1 := sub_le_self _ (by positivity)
  induction fuel generalizing spent x with
  | zero => have cap := log.length_bound hB rate upper; omega
  | succ fuel ih =>
    rw [gapLoop]
    cases sel : gapPick _ base x.remaining with
    | none => exact embedBudget_ok _ (post x ok sel (fun _ => le_rfl) (.refl _ _))
    | some t =>
      have marked := picked_gap sel
      let i := code t marked.1
      have eq : label i = t := label_code t marked.1
      apply truth _ _ ok.rest
      intro out step
      have nextLog := log.append i (fun h => nonnegative_remaining v h _ ok.rest) step.smaller
        (by simpa only [eq] using step.shrinks) (by simpa only [eq] using marked.2)
      apply ih (spent+1) (by omega) (x.coreStep out) (good_add _ ok step) nextLog
      intro y goodY clean shrink trace
      exact post y goodY clean (fun j => (shrink j).trans (step.smaller j))
        ((show Trail v x (x.coreStep out) from ⟨[_],.cons step (.nil _)⟩).trans trace)

def gapLimit (N n B : ℕ) := N*n*(n-1)*(2*B)+1

theorem clear_gaps_ok {n N c b} (hn : 2<n) (hN : 0<N) (v : Profile n) (core : Core n c)
    (truth : Honest v core) (base : Bases N n) (B : ℕ) (hB : 0<B) (x : Frame n)
    {W} (ok : Good v W x.toState)
    (next : Frame n → Program n b)
    (post : ∀ y, Good v W y.toState → gapPick ((1-2/(n:ℝ))^B) base y.remaining = none →
      (∀ i, amount i y.remaining ≤ amount i x.remaining) → Trail v x y → Verified v (next y)) :
    Verified v (gapLoop core base ((1-2/(n:ℝ))^B) next (gapLimit N n B) x) := by
  have pos : 0 < tokenCount N n := by rw [number_labels]; exact Nat.mul_pos (Nat.mul_pos hN (by omega)) (by omega)
  exact gapLoop_ok hn v core truth base B hB next _ 0 (by rw [number_labels]; unfold gapLimit; omega)
    _ ok (Journal.empty base ⟨0,pos⟩ _ _ _) post

end AzizMackenzie.MainSchedule

