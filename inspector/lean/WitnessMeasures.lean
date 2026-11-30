import WitnessPopulation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
namespace AzizMackenzie.WitnessPopulation
open Target MeasureTheory Set PhysicalTarget

noncomputable def width (m : ℕ) : ℝ := ((m:ℝ)+2)⁻¹
noncomputable def lo {m} (k : A m) : ℝ := (k.val:ℝ)*width m
noncomputable def hi {m} (k : A m) : ℝ := ((k.val:ℝ)+1)*width m
noncomputable def slot {m} (k : A m) : Set ℝ := Ioc (lo k) (hi k)

theorem width_pos (m) : 0<width m := by unfold width; positivity
theorem endpoints {m} (k : A m) : 0≤lo k ∧ lo k≤hi k ∧ hi k≤1 := by
  have pos := width_pos m
  have total : ((m:ℝ)+2)*width m=1 := by unfold width; field_simp
  have small : (k.val:ℝ)+1≤(m:ℝ)+2 := by exact_mod_cast k.isLt
  exact ⟨mul_nonneg (by positivity) pos.le, mul_le_mul_of_nonneg_right (by linarith) pos.le,
    (mul_le_mul_of_nonneg_right small pos.le).trans_eq total⟩

theorem slots_apart {m} {i j : A m} (diff : i≠j) : Disjoint (slot i) (slot j) := by
  have p := (width_pos m).le
  have separate {a b : A m} (ab : a.val<b.val) : hi a ≤ lo b := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ab) p
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun eq => diff (Fin.ext eq)) with a|a
  · exact Set.disjoint_left.mpr fun _ x y => (not_lt_of_ge (x.2.trans (separate a))) y.1
  · exact Set.disjoint_left.mpr fun _ x y => (not_lt_of_ge (y.2.trans (separate a))) x.1

noncomputable def mu {m} (i : A m) : Measure ℝ :=
  ∑ k : A m, (weight i k : NNReal) • (volume.restrict (slot k))

noncomputable def profile (m) : Profile (m+2) where
  μ := mu
  finite i := by unfold mu slot; infer_instance
  atomless i := by
    constructor
    intro x
    simp [mu,Measure.finsetSum_apply,Measure.smul_apply,slot]

theorem cell_value {m} (i k : A m) : (mu i).real (slot k) = (weight i k : ℝ)*width m := by
  have computed : mu i (slot k) = (weight i k : NNReal) • volume (slot k) := by
    unfold mu
    rw [Measure.finsetSum_apply]
    rw [Finset.sum_eq_single k]
    · rw [Measure.smul_apply,Measure.restrict_apply (show MeasurableSet (slot k) from measurableSet_Ioc)]
      simp
    · intro l z diff
      rw [Measure.smul_apply,Measure.restrict_apply (show MeasurableSet (slot k) from measurableSet_Ioc)]
      simp [Set.disjoint_iff_inter_eq_empty.mp (slots_apart diff.symm)]
    · simp
  have val : volume.real (slot k) = width m := by
    rw [slot,Real.volume_real_Ioc_of_le (endpoints k).2.1]
    unfold hi lo; ring
  change (mu i (slot k)).toReal = _
  rw [computed]
  simpa [ENNReal.smul_def,ENNReal.toReal_mul,Measure.real] using
    congrArg ((weight i k:ℝ)*·) val

noncomputable def cells {m} (k : A m) : Physical.Cell (m+2) :=
  ⟨(lo k,hi k), fun i => (weight i k : ℝ)*width m⟩

theorem measured {m} (k : A m) : Physical.Cell.Valid (profileVal (profile m)) (cells k) := by
  obtain ⟨l,between,r⟩ := endpoints k
  refine ⟨⟨l,between.trans r⟩, ⟨l.trans between,r⟩,between,?_⟩
  intro i
  letI := (profile m).finite i
  letI := (profile m).atomless i
  have a := interval_mass ((profile m).μ i) l between
  have e : ((profile m).μ i).real (slot k) = ((profile m).μ i).real (Icc (lo k) (hi k)) := measureReal_congr Ioc_ae_eq_Icc
  exact ((cell_value i k).symm.trans e).trans a.symm

end AzizMackenzie.WitnessPopulation
