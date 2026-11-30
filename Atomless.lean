import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-! # Existence of Robertson--Webb Cut answers for physical valuations

On a real interval the value of a closed prefix is continuous for a finite
atomless measure. Every target between zero and the available interval value
is attained by a physical cut point, including for valuations with plateaus.
-/

namespace AzizMackenzie.Atomless
open MeasureTheory Set

/-- The nonatomic finite measure assumption implies continuity of prefix values. -/
theorem continuous_prefix (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] (a b : ℝ) :
    ContinuousOn (fun x : ℝ => μ.real (Icc a x)) (Icc a b) := by
  have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a b) μ := integrableOn_const
  simpa [setIntegral_const] using intervalIntegral.continuousOn_primitive_Icc hint

/-- An exact prefix cut exists for each admissible target in each interval. -/
theorem finiteAtomlessCut (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    {a b t : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ μ.real (Icc a b)) :
    ∃ x ∈ Icc a b, μ.real (Icc a x) = t := by
  have hz : μ.real (Icc a a) = 0 := by simp [measureReal_def]
  exact intermediate_value_Icc hab (continuous_prefix μ a b) ⟨hz.le.trans ht, ht'⟩

end AzizMackenzie.Atomless
