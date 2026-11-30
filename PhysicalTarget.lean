import Physical
import RawValuation
import Target
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.ProjIcc

/-! Relate the cumulative valuations used for ordered-component splitting
to the finite atomless measures and Robertson–Webb replies in the final
specification. Closed components may share endpoints of zero mass. -/

namespace AzizMackenzie.PhysicalTarget

open MeasureTheory Set

/-- Cumulative mass on the original cake. -/
noncomputable def valuation (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] :
    Physical.Valuation where
  cumulative x := μ.real (Icc 0 x)
  monotone := fun _ _ _ _ h => measureReal_mono (Icc_subset_Icc_right h)
  continuous := Atomless.continuous_prefix μ 0 1

theorem interval_mass (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (valuation μ).mass a b = μ.real (Icc a b) := by
  change μ.real (Icc 0 b) - μ.real (Icc 0 a) = μ.real (Icc a b)
  have hd : Disjoint (Icc 0 a) (Ioc a b) :=
    disjoint_left.mpr fun _ hl hr => (not_lt_of_ge hl.2) hr.1
  have add := measureReal_union (μ := μ) hd measurableSet_Ioc
  rw [Icc_union_Ioc_eq_Icc ha hab] at add
  have endpoints : μ.real (Ioc a b) = μ.real (Icc a b) :=
    measureReal_congr Ioc_ae_eq_Icc
  linarith

noncomputable def profileVal {n : ℕ} (p : Target.Profile n) (i : Fin n) :
    Physical.Valuation :=
  @valuation (p.μ i) (p.finite i) (p.atomless i)

theorem profile_interval {n : ℕ} (p : Target.Profile n) (i : Fin n)
    {a b : Target.Point} (h : a ≤ b) :
    (profileVal p i).mass a.val b.val = Target.value (p.μ i) a b := by
  letI := p.finite i
  letI := p.atomless i
  exact interval_mass (p.μ i) a.property.1 h

/-- The two specifications accept exactly the same cut endpoints, even
when an entire interval of endpoints attains the target value. -/
theorem answers_iff {n : ℕ} (p : Target.Profile n) (i : Fin n)
    (a x : Target.Point) (t : ℝ) :
    Target.Answers (p.μ i) a t x ↔
      a.val ≤ x.val ∧ (profileVal p i).mass a.val x.val = t := by
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨h, (profile_interval p i h).trans ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨h, (profile_interval p i h).symm.trans ht⟩

private theorem measurable_carrier (cs : List IntervalLists.Interval) :
    MeasurableSet (IntervalLists.carrier cs) := by
  induction cs with
  | nil => exact MeasurableSet.empty
  | cons _ _ ih => exact measurableSet_Icc.union ih

/-- A valid component cache returns the measure of the actual physical
union. The ordering allows adjacent closed components to meet. -/
theorem cached_union_value {n : ℕ} (p : Target.Profile n) (i : Fin n)
    (xs : List (Physical.Cell n)) (valid : Physical.TableValid (profileVal p) xs)
    (sorted : IntervalLists.Ordered (xs.map Physical.Cell.ends)) :
    Physical.amount i xs = (p.μ i).real (IntervalLists.carrier (xs.map Physical.Cell.ends)) := by
  letI := p.finite i
  letI := p.atomless i
  induction xs with
  | nil => simp [Physical.amount, IntervalLists.carrier]
  | cons c cs ih =>
    have hc := valid c (by simp)
    have hv : Physical.TableValid (profileVal p) cs :=
      fun d hd => valid d (List.mem_cons_of_mem _ hd)
    obtain ⟨before, rest⟩ := List.pairwise_cons.mp sorted
    have hd : AEDisjoint (p.μ i) (Icc c.ends.1 c.ends.2)
        (IntervalLists.carrier (cs.map Physical.Cell.ends)) := by
      apply measure_mono_null (t := {c.ends.2}) ?_ (measure_singleton _)
      intro x hx
      obtain ⟨d, hd, hmem⟩ := IntervalLists.mem_carrier.mp hx.2
      exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 ((before d hd).trans hmem.1))
    have he : c.cached i = (p.μ i).real (Icc c.ends.1 c.ends.2) :=
      (hc.values i).trans (interval_mass (p.μ i) hc.left.1 hc.order)
    simp only [List.map_cons, IntervalLists.carrier, Physical.amount]
    rw [measureReal_union₀ (measurable_carrier _).nullMeasurableSet hd, he, ih hv rest]

/-- Extend a cumulative value constantly beyond the ends of the cake. -/
private noncomputable def extend (v : Physical.Valuation) (x : ℝ) : ℝ :=
  v.cumulative (projIcc 0 1 zero_le_one x).val

private theorem extend_continuous (v : Physical.Valuation) : Continuous (extend v) :=
  v.continuous.restrict.comp continuous_projIcc

private noncomputable def stieltjes (v : Physical.Valuation) : StieltjesFunction ℝ where
  toFun := extend v
  mono' := fun _ _ h => v.monotone (projIcc _ _ zero_le_one _).property
    (projIcc _ _ zero_le_one _).property (monotone_projIcc zero_le_one h)
  right_continuous' := fun _ => (extend_continuous v).continuousAt.continuousWithinAt

private theorem stieltjes_on (v : Physical.Valuation) {x : ℝ} (hx : x ∈ Physical.UnitCake) :
    stieltjes v x = v.cumulative x := by
  change v.cumulative (projIcc 0 1 zero_le_one x).val = v.cumulative x
  rw [projIcc_of_mem zero_le_one hx]

private theorem left_limit (v : Physical.Valuation) (x : ℝ) :
    Function.leftLim (stieltjes v) x = stieltjes v x := by
  have h : Continuous (stieltjes v) := extend_continuous v
  exact h.continuousAt.continuousWithinAt.leftLim_eq

/-- The continuous cumulative interval model induces a Borel measure. -/
noncomputable def measure (v : Physical.Valuation) : Measure ℝ := (stieltjes v).measure

theorem measure_finite (v : Physical.Valuation) : IsFiniteMeasure (measure v) := by
  apply (stieltjes v).isFiniteMeasure_of_forall_abs_le (C := |v.cumulative 0| + |v.cumulative 1|)
  intro x
  let y := projIcc 0 1 (show (0 : ℝ) ≤ 1 by norm_num) x
  have lo := v.monotone (show (0 : ℝ) ∈ Physical.UnitCake by constructor <;> norm_num)
    y.property y.property.1
  have hi := v.monotone y.property (show (1 : ℝ) ∈ Physical.UnitCake by constructor <;> norm_num)
    y.property.2
  change |v.cumulative y.val| ≤ _
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (v.cumulative 0), abs_nonneg (v.cumulative 1)]
  · linarith [le_abs_self (v.cumulative 1), abs_nonneg (v.cumulative 0)]

theorem measure_atomless (v : Physical.Valuation) : NoAtoms (measure v) := by
  constructor
  intro x
  simp only [measure, StieltjesFunction.measure_singleton, left_limit, sub_self, ENNReal.ofReal_zero]

theorem measure_interval (v : Physical.Valuation) {a b : Target.Point} (hab : a ≤ b) :
    Target.value (measure v) a b = v.mass a.val b.val := by
  change ((stieltjes v).measure (Icc a.val b.val)).toReal = _
  rw [StieltjesFunction.measure_Icc, left_limit, stieltjes_on v a.property, stieltjes_on v b.property]
  exact ENNReal.toReal_ofReal (v.nonneg a.property b.property hab)

/-- A family of cumulative valuations can be used as an input to the paper
specification with all interval values exactly preserved. -/
noncomputable def toProfile {n : ℕ} (v : Fin n → Physical.Valuation) : Target.Profile n :=
  ⟨fun i => measure (v i), fun i => measure_finite (v i), fun i => measure_atomless (v i)⟩

theorem toProfile_value {n : ℕ} (v : Fin n → Physical.Valuation) (i : Fin n)
    {a b : Target.Point} (hab : a ≤ b) :
    Target.value ((toProfile v).μ i) a b = (v i).mass a.val b.val :=
  measure_interval (v i) hab

/-- Every agent family satisfying the paper's raw interval axioms has a
target profile with exactly those interval evaluations. -/
theorem raw_profile_value {n : ℕ} (v : Fin n → RawValuation.Input) (i : Fin n)
    {a b : Target.Point} (hab : a ≤ b) :
    Target.value ((toProfile (fun j => (v j).valuation)).μ i) a b =
      (v i).value a.val b.val :=
  (toProfile_value _ i hab).trans ((v i).interval_eq a.property.1 hab b.property.2)

theorem represents_raw_profile {n : ℕ} (v : Fin n → RawValuation.Input) :
    ∃ p : Target.Profile n, ∀ i (a b : Target.Point), a ≤ b →
      Target.value (p.μ i) a b = (v i).value a.val b.val := by
  refine ⟨toProfile (fun i => (v i).valuation), ?_⟩
  intro i a b hab
  exact raw_profile_value v i hab

end AzizMackenzie.PhysicalTarget
