import Main
import Proportional

/-! # Physical proportional allocation after Main's first n calls to Core

Each step supplies its actual physical partition of the entering residue,
its envy inequalities and the cutter's whole-piece value as in Lemma 4.5.
Taking the union of the n awards to each recipient produces the partial
allocation asserted in Section 5. All additive accounting derives from the
measures and the disjoint partitions. -/

open MeasureTheory
open scoped BigOperators
namespace AzizMackenzie.MainSweep
open AzizMackenzie.Main

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

/-- Physical outputs of the first n calls. Only indices below n are used. -/
structure Rounds (μ : Fin n → Measure X) (cutter : ℕ → Fin n) where
  residue : ℕ → Set X
  used : ℕ → Set X
  award : ℕ → Fin n → Set X
  split : ∀ t < n, used t ∪ residue (t + 1) = residue t
  sep : ∀ t < n, Disjoint (used t) (residue (t + 1))
  measurable : ∀ t ≤ n, MeasurableSet (residue t)
  partition : ∀ t < n, Division (used t) (award t)
  envy : ∀ t < n, EnvyFree μ (award t)
  full : ∀ t < n, (μ (cutter t)).real (residue t) =
    (n : ℝ) * (μ (cutter t)).real (award t (cutter t))

/-- The cumulative physical region, computed by union in round order. -/
def collect (p : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | k + 1 => collect p k ∪ p k

variable {μ : Fin n → Measure X} [∀ i, IsFiniteMeasure (μ i)]
variable {cutter : ℕ → Fin n} (r : Rounds μ cutter)

omit [∀ i, IsFiniteMeasure (μ i)] in
/-- The awards and remaining residue always cover exactly the initial cake,
with no physical overlap. -/
theorem prefix_partition (k : ℕ) (hk : k ≤ n) :
    Division (collect r.used k) (fun i => collect (fun t => r.award t i) k) ∧
      Disjoint (collect r.used k) (r.residue k) ∧
      collect r.used k ∪ r.residue k = r.residue 0 := by
  induction k with
  | zero =>
    constructor
    · exact ⟨fun _ => MeasurableSet.empty, fun _ _ _ => by simp [collect],
        by simp [collect]⟩
    · simp [collect]
  | succ t ih =>
    have ht : t < n := hk
    obtain ⟨hpart, hdisj, hcov⟩ := ih ht.le
    have hu : r.used t ⊆ r.residue t := r.split t ht ▸ Set.subset_union_left
    have hr : r.residue (t+1) ⊆ r.residue t := r.split t ht ▸ Set.subset_union_right
    refine ⟨combine_division hpart (r.partition t ht) (hdisj.mono_right hu), ?_, ?_⟩
    · exact disjoint_sup_left.mpr ⟨hdisj.mono_right hr, r.sep t ht⟩
    · change (collect r.used t ∪ r.used t) ∪ r.residue (t+1) = r.residue 0
      rwa [Set.union_assoc, r.split t ht]

theorem award_value (k : ℕ) (hk : k ≤ n) (i j : Fin n) :
    (μ i).real (collect (fun t => r.award t j) k) =
      Proportional.total (fun t a b => (μ a).real (r.award t b)) k i j := by
  induction k with
  | zero => simp [collect, Proportional.total]
  | succ t ih =>
    have ht : t < n := hk
    obtain ⟨p, disj, _⟩ := prefix_partition r t ht.le
    have hu : r.used t ⊆ r.residue t := r.split t ht ▸ Set.subset_union_left
    change (μ i).real (collect (fun t => r.award t j) t ∪ r.award t j) = _
    rw [measureReal_union (disj.mono (p.within j) ((r.partition t ht).within j |>.trans hu))
      ((r.partition t ht).measurable j), ih ht.le, Proportional.total_succ]

/-- On the first n least-used-cutter rounds the disjoint physical unions give
an envy-free allocation worth at least one nth of the original cake to every
recipient. Region membership describes even the unallocated residue exactly. -/
theorem initial_physical_allocation (hn : 0 < n)
    (least : ∀ t < n, ∀ i, (Proportional.turns cutter t (cutter t)).card ≤
      (Proportional.turns cutter t i).card) :
    let shares := fun i => collect (fun t => r.award t i) n
    Division (collect r.used n) shares ∧ Disjoint (collect r.used n) (r.residue n) ∧
    collect r.used n ∪ r.residue n = r.residue 0 ∧ EnvyFree μ shares ∧
    ∀ i, (μ i).real (r.residue 0) / (n : ℝ) ≤ (μ i).real (shares i) := by
  have balance (t : ℕ) (ht : t < n) (i : Fin n) :
      (μ i).real (r.residue t) =
      (μ i).real (r.residue (t+1)) + ∑ j, (μ i).real (r.award t j) := by
    have hp := r.partition t ht
    calc
      (μ i).real (r.residue t) = (μ i).real (r.used t) + (μ i).real (r.residue (t+1)) := by
        rw [← r.split t ht]
        exact measureReal_union (r.sep t ht) (r.measurable _ ht)
      _ = _ := by
        rw [← hp.covers, measureReal_iUnion_fintype (fun i j hij => hp.disjoint i j hij) hp.measurable, add_comm]
  obtain ⟨hef, hprop⟩ := Proportional.initial_sweep
    (fun t i j => (μ i).real (r.award t j)) (fun t i => (μ i).real (r.residue t)) hn
    cutter least balance (fun _ _ _ => measureReal_nonneg) r.envy r.full
  obtain ⟨p, d, u⟩ := prefix_partition r n le_rfl
  refine ⟨p, d, u, fun i j => ?_, fun i => ?_⟩
  · simpa only [award_value r n le_rfl] using hef i j
  · simpa only [award_value r n le_rfl] using hprop i

#print axioms initial_physical_allocation
end AzizMackenzie.MainSweep
