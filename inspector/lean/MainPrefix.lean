import MainRounds
import MainCoreChecked
import MainUnit
import QueryPost
namespace AzizMackenzie.MainSchedule
open Target Physical Main ResidueLift ExtractionMarks MeasuredExits Set MeasureTheory

theorem Good.turn_value {n} (p : Profile n) (hn : 0<n) {W : Set ℝ}
    {s : State n} (good : Good p W s) {i : Fin n} {out : Answer n} (cut : Local p i s.remaining out) :
    (p.μ i).real W / (n:ℝ) ≤ (s.add out).cash i i := by
  letI := p.finite i
  have whole : (p.μ i).real W = (p.μ i).real (bank s) + (p.μ i).real (area s.remaining) :=
    good.cover ▸ measureReal_union good.apart (area_meas _)
  have bound : (p.μ i).real (bank s) ≤ (n:ℝ)*s.cash i i := by
    rw [←good.division.covers,measureReal_iUnion_fintype good.division.disjoint good.division.measurable]
    calc
      _ ≤ ∑ _ : Fin n, s.cash i i := Finset.sum_le_sum fun a _ => (good.fair i a).trans_eq (good.cash i i).symm
      _ = _ := by simp
  obtain ⟨_,_,own,_⟩ := cut.full
  change _ ≤ s.cash i i + amount i (out.assigned i)
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [own,value_area p i _ good.rest.valid good.rest.ordered,whole,add_div]
  have previous : (p.μ i).real (bank s) / (n:ℝ) ≤ s.cash i i :=
    (div_le_iff₀ pos).mpr (by simpa [mul_comm] using bound)
  exact add_le_add previous le_rfl

theorem Generated.cash_mono {n} {p : Profile n} {hn first s k base final}
    (calls : Generated p hn first s k base final) (i : Fin n) : s.cash i i ≤ final.cash i i := by
  induction calls with
  | nil => exact le_rfl
  | step call later ih =>
    apply le_trans _ ih
    change _ ≤ _ + amount _ _
    have val := value_area p i _ (call.share i).valid (call.share i).ordered
    rw [val]
    exact le_add_of_nonneg_right measureReal_nonneg

theorem Generated.visited {n} {p : Profile n} {hn first s k base final}
    (calls : Generated p hn first s k base final) {W : Set ℝ} (good : Good p W s) (i : Fin n)
    (visit : ∃ j<k, cyclic hn (first+j) = i) : (p.μ i).real W/(n:ℝ) ≤ final.cash i i := by
  induction calls with
  | nil => obtain ⟨j,lt,_⟩ := visit; omega
  | @step first s k a b last cut rest ih =>
    obtain ⟨j,lt,turn⟩ := visit
    cases j with
    | zero =>
      simp only [Nat.add_zero] at turn
      subst i
      exact (good.turn_value p hn cut).trans (rest.cash_mono _)
    | succ j =>
      apply ih (good_add p good cut)
      exact ⟨j,by omega,by simpa [Nat.add_assoc,Nat.add_comm j 1,Nat.add_left_comm] using turn⟩

def ProportionalPart {n} (p : Profile n) (whole : Set ℝ) (a : Allocation n) : Prop :=
  (∀ i, holdings a i ⊆ whole) ∧ Pairwise (fun i j => Disjoint (holdings a i) (holdings a j)) ∧
  EnvyFree p.μ (holdings a) ∧ ∀ i, (p.μ i).real whole/(n:ℝ) ≤ (p.μ i).real (holdings a i)

theorem prefix_prop {n} (p : Profile n) (pos : 0<n) {input : Table n} (checked : MeasuredExits.Checked p input)
    {base : Bases n n} {last : State n} (calls : Generated p pos 0 (start input) n base last)
    (good : Good p (area input) last) : ProportionalPart p (area input) last.cake := by
  refine ⟨fun i => (good.division.within i).trans (good.cover ▸ subset_union_left),good.division.disjoint,good.fair,?_⟩
  intro i
  rw [←good.cash]
  exact calls.visited (start_ok p input checked) i ⟨i.val,i.isLt,Fin.ext (by simp [cyclic,Nat.mod_eq_of_lt i.isLt])⟩

end AzizMackenzie.MainSchedule

