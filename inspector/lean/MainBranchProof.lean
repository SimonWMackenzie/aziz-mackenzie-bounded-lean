import MainControl
import MainArchive
import MainSweepAll
import MainCharge
import MainBounds

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks Set MeasureTheory

noncomputable def fraction (n B : ℕ) : ℝ := (1-2/(n:ℝ))^B

structure Scales (n N B : ℕ) : Prop where
  agents : 2<n
  snapshots : 0<N
  batches : 0<B
  positive : 0<fraction n B
  small : fraction n B < 1/2
  reserved : (N*n*(n-1):ℕ)*fraction n B < 1/2
  contraction : (n:ℝ)^2 * fraction n B ≤ 1

theorem printed_scales {n} (h : 5≤n) : Scales n (MainBounds.snapshots n) (MainBounds.batches n) := by
  have hn : (5:ℝ)≤n := by exact_mod_cast h
  have pos : (0:ℝ)<n := by linarith
  let f := fraction n (MainBounds.batches n)
  obtain ⟨loss,fast⟩ := MainBounds.shrink_small h
  change (MainBounds.bonusCount n:ℝ)*f < 1/(2*n) at loss
  change f < 1/(4*(n:ℝ)^2) at fast
  have speed := (lt_div_iff₀ (show 0<4*(n:ℝ)^2 by positivity)).mp fast
  have ff : 0<f := pow_pos (sub_pos.mpr ((div_lt_one pos).mpr (by linarith))) _
  have low : 1/(2*(n:ℝ)) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have rate : (n:ℝ)^2*f ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) ff.le]
  refine ⟨by omega,by unfold MainBounds.snapshots; exact pow_pos (by omega) _,
    by unfold MainBounds.batches; exact pow_pos (by omega) _, ff,?_,loss.trans_le low,rate⟩
  have bound : 2≤(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-5)]
  nlinarith [mul_le_mul_of_nonneg_right bound ff.le]

inductive Acceptable {n N} (v : Profile n) (W : Set ℝ) (sealed : State n) (base : Bases N n) (f : ℝ) :
    Branch n → Prop where
  | dominant {x D} (valid : Good v W x.toState) (archive : Archive v sealed x)
      (members : D.Nonempty) (short : D.card<n) (test : dominated D (gain x.toState) x.remaining = true) :
      Acceptable v W sealed base f (.dominant x D)
  | separated {z E} (archive : Archive v sealed z) (e : MeasuredExits.Checked v E)
      (V : Set ℝ) (state : Good v V z.toState) (held : Held W E V)
      (stop : middleGroup E z.remaining = ∅)
      (sizes : 0 < (highGroup E z.remaining).card ∧ (highGroup E z.remaining).card < n ∧
        0 < ((highGroup E z.remaining)ᶜ).card ∧ ((highGroup E z.remaining)ᶜ).card < n) :
      Acceptable v W sealed base f (.separated z E)
  | ready {x rows tail} (valid : Good v W x.toState) (archive : Archive v sealed x)
      (positive : ∀ i, 0<amount i x.remaining)
      (clear : ∀ j ∈ familyJobs base, Clear f (fun i => amount i x.remaining) j)
      (path : PassPath v f (familyJobs base) [] x.remaining (.success rows tail)) :
      Acceptable v W sealed base f (.ready x rows tail)

theorem values_split {n} (v : Profile n) {E R U : Table n} (he : MeasuredExits.Checked v E)
    (hr : MeasuredExits.Checked v R) (hu : MeasuredExits.Checked v U)
    (dis : Disjoint (area E) (area R)) (cov : area E ∪ area R = area U) (i : Fin n) :
    amount i E + amount i R = amount i U := by
  letI := v.finite i
  rw [value_area v i _ he.valid he.ordered,value_area v i _ hr.valid hr.ordered,
    ← measureReal_union dis (area_meas _),cov,←value_area v i _ hu.valid hu.ordered]

end AzizMackenzie.MainSchedule