import ChildGroups
import GoLeftPoolQuery
import Discrepancy

/-! Decide the exiting groups from physical masses previously returned by
Cut/Eval. A lower bound on a dominance margin may be used even if some
irrevocably banked child shares have no cache. -/
namespace AzizMackenzie.MeasuredExits
open Target Physical PhysicalTarget IntervalLists ExtractionMarks Main ResidueLift Set MeasureTheory

abbrev Table (n : ℕ) := List (Physical.Cell n)
structure Checked {n : ℕ} (v : Profile n) (xs : Table n) : Prop where
  valid : TableValid (profileVal v) xs
  ordered : Ordered (xs.map Physical.Cell.ends)

noncomputable def rows {n : ℕ} (xs : Table n) := fromTable (fun _ => false) xs
noncomputable def asCells {n : ℕ} (xs : Table n) := cells (rows xs)

theorem physical_region {n} (v : Profile n) (xs : Table n) (h : Checked v xs) :
    ResidueLift.region (rows xs) = ExtractionMarks.area xs :=
  GoLeftPhysical.virtual_region v xs h.valid

theorem physical_value {n} (v : Profile n) (i : Fin n) (xs : Table n) (h : Checked v xs) :
    amount i xs = (v.μ i).real (piece (asCells xs)) := by
  change amount i xs = (v.μ i).real (ResidueLift.region (rows xs))
  rw [physical_region v xs h]
  exact value_area v i xs h.valid h.ordered

theorem rows_checked {n} (v : Profile n) (xs : Table n) (h : Checked v xs) :
    Sound v (rows xs) := fromTable_sound v _ xs h.valid h.ordered

noncomputable def highGroup {n : ℕ} (E R : Table n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (n:ℝ) * amount i R ≤ amount i E
noncomputable def middleGroup {n : ℕ} (E R : Table n) : Finset (Fin n) :=
  Finset.univ.filter fun i => amount i R / (n:ℝ) ≤ amount i E ∧ amount i E < (n:ℝ)*amount i R

@[simp] theorem high_member {n} (E R : Table n) (i : Fin n) :
    i ∈ highGroup E R ↔ (n:ℝ) * amount i R ≤ amount i E := by simp [highGroup]
@[simp] theorem middle_member {n} (E R : Table n) (i : Fin n) :
    i ∈ middleGroup E R ↔ Discrepancy.middle (n:ℝ) (amount i R) (amount i E) := by
  simp [middleGroup, Discrepancy.middle]

theorem discrepancy_test_sound {n} (hn : 0 < n) (v : Profile n) (E R : Table n)
    (he : Checked v E) (hr : Checked v R) (stop : middleGroup E R = ∅) :
    (∀ i ∈ highGroup E R, (n:ℝ)*(v.μ i).real (area R) ≤ (v.μ i).real (area E)) ∧
    (∀ i, i ∉ highGroup E R → (n:ℝ)*(v.μ i).real (area E) ≤ (v.μ i).real (area R)) := by
  have amounts (i : Fin n) := And.intro (value_area v i R hr.valid hr.ordered)
    (value_area v i E he.valid he.ordered)
  constructor
  · intro i hi
    rw [←(amounts i).1,←(amounts i).2]
    exact (high_member E R i).mp hi
  · intro i hi
    have clean : ¬ Discrepancy.middle (n:ℝ) (amount i R) (amount i E) := by
      intro mid
      have bad := (middle_member E R i).mpr mid
      simp [stop] at bad
    have low := (Discrepancy.exit_partition clean).resolve_left (fun h => hi ((high_member E R i).mpr h))
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [←(amounts i).1,←(amounts i).2,mul_comm]
    exact ((lt_div_iff₀ pos).mp low).le

/-- The significant witness belongs to the high group when the middle band
has emptied. A strictly low witness then makes both recursive calls proper. -/
theorem discrepancy_populations {n : ℕ} (hn : 0 < n) (E R : Table n)
    (stop : middleGroup E R = ∅) (w a : Fin n)
    (significant : amount w R ≤ (n:ℝ)*amount w E) (small : amount a E < (n:ℝ)*amount a R) :
    0 < (highGroup E R).card ∧ (highGroup E R).card < n ∧
    0 < ((highGroup E R)ᶜ).card ∧ ((highGroup E R)ᶜ).card < n := by
  have noMid : ¬ Discrepancy.middle (n:ℝ) (amount w R) (amount w E) := by
    intro mid
    have bad := (middle_member E R w).mpr mid
    simp [stop] at bad
  have hw := Discrepancy.dynamic_witness_high (by exact_mod_cast hn) significant noMid
  have inside : w ∈ highGroup E R := (high_member _ _ _).mpr hw
  have outside : a ∉ highGroup E R := fun h => small.not_ge ((high_member E R a).mp h)
  have proper : highGroup E R ⊂ Finset.univ := by
    refine Finset.ssubset_univ_iff.mpr ?_
    intro eq
    exact outside (by simp [eq])
  have hcard := Finset.card_lt_card proper
  exact recursive_populations _ ⟨w,inside⟩ (by simpa using hcard)


/-- A cache-only test for a specified exit family. A margin can consist of
the full difference of two measured shares or any certified lower bound. -/
noncomputable def dominated {n} (D : Finset (Fin n)) (margin : Fin n → Fin n → ℝ)
    (R : Table n) : Bool :=
  decide (∀ i, i ∉ D → ∀ j ∈ D, amount i R ≤ margin i j)

theorem dominance_test_sound {n} (v : Profile n) (a : Allocation n) (D : Finset (Fin n))
    (R : Table n) (h : Checked v R) (margin : Fin n → Fin n → ℝ)
    (bank : ∀ i, i ∉ D → ∀ j ∈ D, margin i j ≤
      (v.μ i).real (holdings a i) - (v.μ i).real (holdings a j))
    (test : dominated D margin R = true) :
    ∀ i, i ∉ D → ∀ j ∈ D, (v.μ i).real (holdings a j) + (v.μ i).real (area R) ≤
      (v.μ i).real (holdings a i) := by
  intro i hi j hj
  have available := of_decide_eq_true test i hi j hj
  rw [value_area v i R h.valid h.ordered] at available
  have credit := bank i hi j hj
  linarith

noncomputable def tableHoldings {n} (t : Fin n → Table n) : Allocation n := fun i => asCells (t i)
def difference {n} (t : Fin n → Table n) (i j : Fin n) : ℝ := amount i (t i) - amount i (t j)

theorem difference_exact {n} (v : Profile n) (t : Fin n → Table n) (ok : ∀ i, Checked v (t i))
    (i j : Fin n) : difference t i j = (v.μ i).real (holdings (tableHoldings t) i) -
      (v.μ i).real (holdings (tableHoldings t) j) := by
  exact congrArg₂ (· - ·) (physical_value v i _ (ok i)) (physical_value v i _ (ok j))

end AzizMackenzie.MeasuredExits

