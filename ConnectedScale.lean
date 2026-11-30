import ConnectedDriver
import ConnectedLengths

namespace AzizMackenzie.ConnectedLengths
open Target ConnectedCuts Physical PhysicalTarget MeasureTheory Set
variable {n : ℕ}

noncomputable def flags (value : Fin n → ℝ) (i : Fin n) : Bool := decide (value i = 0)
noncomputable def threshold (value : Fin n → ℝ) (i : Fin n) : ℝ :=
  (if value i = 0 then 1 else value i)/(3*n)

theorem cake_value (p : Profile n) (i : Fin n) : value (p.μ i) Target.start Target.finish = (p.μ i).real Target.cake := rfl

theorem effective (p : Profile n) (two : 2 ≤ n) (totals : Fin n → ℝ)
    (measured : ∀ i, totals i = (p.μ i).real Target.cake) :
    let v := mixed p (flags totals)
    (∀ i, 0 < threshold totals i) ∧
    (∀ i, (profileVal v i).mass Target.start Target.finish = 3*n*threshold totals i) ∧
    (∀ i, threshold totals i = (v.μ i).real Target.cake / (3*n)) := by
  let v := mixed p (flags totals)
  have positive : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have total (i : Fin n) : (v.μ i).real Target.cake = (if totals i = 0 then 1 else totals i) := by
    by_cases zero : totals i = 0
    · change value (v.μ i) Target.start Target.finish = _
      simp only [v,mixed,flags,zero,decide_true,if_true]
      convert length_value Target.start Target.finish (show Target.start ≤ Target.finish by norm_num [Target.start,Target.finish]) using 1 <;> norm_num [Target.start,Target.finish]
    · simpa [v,mixed,flags,zero] using (measured i).symm
  refine ⟨?_,?_,fun i => by rw [total]; rfl⟩
  · intro i
    unfold threshold
    have num : 0 < (if totals i = 0 then 1 else totals i) := by
      split
      · norm_num
      · rename_i nonzero
        exact lt_of_le_of_ne (by rw [measured i]; exact measureReal_nonneg) (Ne.symm nonzero)
    exact div_pos num (by positivity)
  · intro i
    calc
      (profileVal v i).mass Target.start Target.finish = (v.μ i).real Target.cake :=
        profile_interval v i (by norm_num [Target.start,Target.finish])
      _ = 3*n*threshold totals i := by rw [total,threshold]; field_simp

theorem physical_of_effective {p : Profile n} (xs : Fin n → ℝ) (measured : ∀ i, xs i = (p.μ i).real Target.cake)
    {a : Allocation n} (h : PartialResult (mixed p (flags xs)) a) : PartialResult p a := by
  refine ⟨h.cake,h.connected,h.nonempty,h.separate,?_,?_⟩
  · intro i
    by_cases zero : xs i=0
    · rw [←measured,zero,zero_div]
      exact measureReal_nonneg
    · simpa [mixed,flags,zero] using h.floor i
  · intro i j
    by_cases zero : xs i=0
    · letI := p.finite i
      have blank (j : Fin n) : (p.μ i).real (Target.piece (a j))=0 :=
        le_antisymm ((measureReal_mono (h.cake _)).trans_eq ((measured i).symm.trans zero)) measureReal_nonneg
      rw [blank j,blank i]
    · simpa [mixed,flags,zero] using h.envy i j

end AzizMackenzie.ConnectedLengths

