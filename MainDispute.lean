import MainTests
import Discrepancy

namespace AzizMackenzie.MainSchedule
open Target Physical Main ResidueLift ExtractionMarks MeasuredExits Set MeasureTheory

noncomputable def dispatchMiddle {n} (E R : Table n) : Option (Fin n) :=
  if h : (middleGroup E R).Nonempty then some ((middleGroup E R).min' h) else none

theorem dispatchMiddle_some {n} {E R : Table n} {i} (h : dispatchMiddle E R = some i) :
    Discrepancy.middle (n:ℝ) (amount i R) (amount i E) := by
  unfold dispatchMiddle at h
  split at h
  next yes => exact (middle_member _ _ _).mp ((Option.some.inj h) ▸ Finset.min'_mem _ yes)
  next => contradiction

theorem dispatchMiddle_none {n} {E R : Table n} (h : dispatchMiddle E R = none) :
    middleGroup E R = ∅ := by
  unfold dispatchMiddle at h
  split at h
  next => contradiction
  next no => exact Finset.not_nonempty_iff_eq_empty.mp no

def repeated {n} (B : ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate B i)

theorem repeated_length (n B : ℕ) : (repeated (n:=n) B).length = n*B := by
  simp [repeated,List.length_flatMap]

noncomputable def block {n c b} (core : Core n c) (B : ℕ) (i : Fin n) (x : Frame n)
    (next : Frame n → Program n b) : Program n (b+B*c) :=
  embedBudget (by rw [List.length_replicate,height_eq]) (sweep core (List.replicate B i) x next)

theorem block_ok {n c b} (v : Profile n) (core : Core n c) (truth : Honest v core)
    (B : ℕ) (i : Fin n) (x : Frame n) {W} (valid : Good v W x.toState)
    (next : Frame n → Program n b) (post : ∀ y, Steps v (List.replicate B i) x y →
      Good v W y.toState → Verified v (next y)) : Verified v (block core B i x next) :=
  embedBudget_ok _ (sweep_ok v core truth _ x valid next post)

private theorem height_ge (c b k : ℕ) : b ≤ height c b k := by rw [height_eq]; omega

/-- Each iteration uses the updated physical residue returned by the previous block. -/
noncomputable def middleLoop {n c b} (core : Core n c) (B : ℕ) (E : Table n)
    (next : Frame n → Program n b) : (fuel : ℕ) → Frame n → Program n (height (B*c) b fuel)
  | 0, x => next x
  | fuel+1, x =>
    match dispatchMiddle E x.remaining with
    | none => embedBudget (height_ge _ _ _) (next x)
    | some i => block core B i x (middleLoop core B E next fuel)

/-- Agents removed from 'pending' have become high and stay high as the
residue shrinks. The bound n does not introduce a new protocol outcome. -/
theorem middleLoop_ok {n c b} (hn : 2 ≤ n) (v : Profile n) (core : Core n c) (truth : Honest v core)
    (B : ℕ) (E : Table n) (rate : (n:ℝ)^2 * (1-2/(n:ℝ))^B ≤ 1)
    (next : Frame n → Program n b) (fuel : ℕ) (x : Frame n) {W}
    (good : Good v W x.toState) (pending : Finset (Fin n)) (cap : pending.card ≤ fuel)
    (settled : ∀ j, j ∉ pending → Discrepancy.high (n:ℝ) (amount j x.remaining) (amount j E))
    (post : ∀ y, Good v W y.toState → middleGroup E y.remaining = ∅ →
      (∀ i, amount i y.remaining ≤ amount i x.remaining) → Trail v x y → Verified v (next y)) :
    Verified v (middleLoop core B E next fuel x) := by
  classical
  induction fuel generalizing x pending with
  | zero =>
    have empty : pending = ∅ := Finset.card_eq_zero.mp (by omega)
    have no : middleGroup E x.remaining = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j m
      exact (not_lt_of_ge (settled j (by simp [empty]))) ((middle_member _ _ _).mp m).2
    exact post x good no (fun _ => le_rfl) (.refl _ _)
  | succ fuel ih =>
    rw [middleLoop]
    cases sel : dispatchMiddle E x.remaining with
    | none =>
      exact embedBudget_ok _ (post x good (dispatchMiddle_none sel) (fun _ => le_rfl) (.refl _ _))
    | some i =>
      have mid := dispatchMiddle_some sel
      have mem : i ∈ pending := by by_contra no; exact (not_lt_of_ge (settled i no)) mid.2
      apply block_ok v core truth B i x good
      intro y steps goodY
      have ni : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have high := Discrepancy.block_makes_high ni (nonnegative_remaining v i _ good.rest)
        rate (steps.block i B hn) mid
      apply ih y goodY (pending.erase i) (by rw [Finset.card_erase_of_mem mem]; omega)
      · intro j absent
        by_cases eq : j = i
        · subst j; exact high
        · have old : j∉pending := fun present => absent (Finset.mem_erase.mpr ⟨eq,present⟩)
          exact Discrepancy.high_persists ni.le (steps.mono j) (settled j old)
      · intro z goodZ no small trace
        exact post z goodZ no (fun j => (small j).trans (steps.mono j)) ((show Trail v x y from ⟨_,steps⟩).trans trace)

noncomputable def dispute {n c b} (core : Core n c) (B : ℕ) (E : Table n)
    (x : Frame n) (next : Frame n → Program n b) :=
  sweep core (repeated B) x (middleLoop core B E next n)

theorem dispute_ok {n c b} (hn : 2≤n) (v : Profile n) (core : Core n c) (truth : Honest v core)
    (B : ℕ) (E : Table n) (rate : (n:ℝ)^2*(1-2/(n:ℝ))^B ≤ 1) (x : Frame n) {W}
    (ok : Good v W x.toState) (next : Frame n → Program n b) (post : ∀ y z,
      Steps v (repeated B) x y → Good v W z.toState → middleGroup E z.remaining = ∅ →
      (∀ i, amount i z.remaining ≤ amount i y.remaining) → Trail v y z → Verified v (next z)) :
    Verified v (dispute core B E x next) := by
  apply sweep_ok v core truth _ x ok
  intro y steps goodY
  apply middleLoop_ok hn v core truth B E rate next n y goodY Finset.univ (by simp)
  · simp
  · intro z gz no small trace
    exact post y z steps gz no small trace

end AzizMackenzie.MainSchedule

