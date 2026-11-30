import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # ConnectedPieces, Algorithm 6

The update, induction over all rounds, and component-count estimate in Theorem 5.2.
A subdivision and the actual SubCore output supply the per-round hypotheses.
The development does not implement the Cut queries or prove correctness of SubCore.
The packing statement uses a positive one-third-proportional cutoff. -/
namespace AzizMackenzie.Connected

variable {A P X : Type*}

abbrev Holding (A P : Type*) := A → Option P

/-- A missing holding is compared against the threshold specified by line 8. -/
def reserve (v : A → P → ℝ) (t : A → ℝ) (s : Holding A P) (i : A) : ℝ :=
  match s i with
  | none => t i
  | some p => v i p

def Holds (s : Holding A P) (i : A) : Prop := ∃ p, s i = some p

/-- The invariant for both assigned and unassigned agents. The support function
may, for example, take the interiors of interval pieces to ignore endpoints. -/
structure Good (v : A → P → ℝ) (t : A → ℝ) (shape : P → Prop)
    (support : P → Set X) (s : Holding A P) : Prop where
  floor : ∀ i p, s i = some p → t i ≤ v i p
  comparisons : ∀ i j p, s j = some p → v i p ≤ reserve v t s i
  shaped : ∀ i p, s i = some p → shape p
  separate : ∀ i j p q, i ≠ j → s i = some p → s j = some q →
    Disjoint (support p) (support q)

/-- All agents' offers, including the cutter's unallocated whole piece.
The geometric and envy inequalities here are the subroutine interface. -/
structure Offer (v : A → P → ℝ) (t : A → ℝ) (shape : P → Prop)
    (support : P → Set X) (s : Holding A P) (c : A) where
  piece : A → P
  vacant : s c = none
  cutterValue : v c (piece c) = t c
  envyFree : ∀ i j, v i (piece j) ≤ v i (piece i)
  shaped : ∀ i, shape (piece i)
  separate : ∀ i j, i ≠ j → Disjoint (support (piece i)) (support (piece j))
  residue : ∀ i p, s i = some p → ∀ j, Disjoint (support p) (support (piece j))

variable {v : A → P → ℝ} {t : A → ℝ} {shape : P → Prop} {support : P → Set X}
    {s : Holding A P} {c : A}

/-- The cutter keeps its offer. Every other agent keeps a new offer precisely
when it improves strictly on the old holding or, if empty, on the threshold. -/
noncomputable def update (o : Offer v t shape support s c) : Holding A P := by
  classical
  exact fun i => if i = c ∨ reserve v t s i < v i (o.piece i)
    then some (o.piece i) else s i

theorem reserve_update (o : Offer v t shape support s c) (i : A) :
    reserve v t (update o) i = max (reserve v t s i) (v i (o.piece i)) := by
  classical
  by_cases h : i = c ∨ reserve v t s i < v i (o.piece i)
  · have hr : reserve v t s i ≤ v i (o.piece i) := by
      rcases h with rfl | hlt
      · simp [reserve, o.vacant, o.cutterValue]
      · exact hlt.le
    rw [max_eq_right hr]
    have h' : update o i = some (o.piece i) := by simp [update, h]
    simp [reserve, h']
  · have hr : v i (o.piece i) ≤ reserve v t s i :=
      le_of_not_gt (fun hh => h (Or.inr hh))
    rw [max_eq_left hr]
    have h' : update o i = s i := by simp [update, h]
    simp [reserve, h']

theorem update_origin (o : Offer v t shape support s c) {i p}
    (hp : update o i = some p) : s i = some p ∨ o.piece i = p := by
  classical
  unfold update at hp
  split at hp
  · exact Or.inr (Option.some.inj hp)
  · exact Or.inl hp

theorem holds_update (o : Offer v t shape support s c) (i : A)
    (hi : Holds s i ∨ i = c) : Holds (update o) i := by
  classical
  by_cases h : i = c ∨ reserve v t s i < v i (o.piece i)
  · exact ⟨o.piece i, by simp [update, h]⟩
  · obtain ⟨p, hp⟩ := hi.resolve_right (fun hc => h (Or.inl hc))
    exact ⟨p, by simp [update, h, hp]⟩

theorem update_good (o : Offer v t shape support s c) (g : Good v t shape support s) :
    Good v t shape support (update o) := by
  classical
  have base (i : A) : t i ≤ reserve v t s i := by
    cases h : s i with
    | none => simp [reserve, h]
    | some p => simpa [reserve, h] using g.floor i p h
  constructor
  · intro i p hp
    have hh := (base i).trans (le_max_left (reserve v t s i) (v i (o.piece i)))
    rw [← reserve_update o i] at hh
    simpa [reserve, hp] using hh
  · intro i j p hp
    rw [reserve_update]
    rcases update_origin o hp with h | rfl
    · exact (g.comparisons i j p h).trans (le_max_left _ _)
    · exact (o.envyFree i j).trans (le_max_right _ _)
  · intro i p hp
    rcases update_origin o hp with h | rfl
    · exact g.shaped i p h
    · exact o.shaped i
  · intro i j p q hij hp hq
    rcases update_origin o hp with h | rfl <;> rcases update_origin o hq with h' | rfl
    · exact g.separate i j p q hij h h'
    · exact o.residue i p h j
    · exact (o.residue j q h' i).symm
    · exact o.separate i j hij

/-- Actual round structure, including the skip for a cutter already holding cake. -/
inductive Run (v : A → P → ℝ) (t : A → ℝ) (shape : P → Prop) (support : P → Set X) :
    List A → Holding A P → Holding A P → Prop
  | nil (s : Holding A P) : Run v t shape support [] s s
  | skip {i : A} {l : List A} {s f : Holding A P} (held : Holds s i) (tail : Run v t shape support l s f) :
      Run v t shape support (i :: l) s f
  | take {i : A} {l : List A} {s f : Holding A P} (o : Offer v t shape support s i)
      (tail : Run v t shape support l (update o) f) :
      Run v t shape support (i :: l) s f

theorem run_good {order : List A} {f : Holding A P}
    (run : Run v t shape support order s f) (g : Good v t shape support s) :
    Good v t shape support f ∧ ∀ i, Holds s i ∨ i ∈ order → Holds f i := by
  induction run with
  | nil => exact ⟨g, by simp⟩
  | @skip j l s f held tail ih =>
    obtain ⟨gg, keep⟩ := ih g
    refine ⟨gg, fun i hi => keep i ?_⟩
    rcases hi with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with rfl | hh
      · exact Or.inl held
      · exact Or.inr hh
  | @take j l s f o tail ih =>
    obtain ⟨gg, keep⟩ := ih (update_good o g)
    refine ⟨gg, fun i hi => keep i ?_⟩
    rcases hi with h | h
    · exact Or.inl (holds_update o i (Or.inl h))
    · rcases List.mem_cons.mp h with hj | hh
      · exact Or.inl (holds_update o i (Or.inr hj))
      · exact Or.inr hh

/-- On a completed run, each agent holds a piece of at least the threshold,
weakly prefers it to every other final holding, and the prescribed shape
and disjointness of pieces are preserved. -/
theorem completed_run {order : List A} {f : Holding A P}
    (allAgents : ∀ i, i ∈ order)
    (run : Run v t shape support order (fun _ => none) f) :
    Good v t shape support f ∧ ∀ i, ∃ p, f i = some p ∧ t i ≤ v i p ∧
      shape p ∧ ∀ j q, f j = some q → v i q ≤ v i p := by
  have empty : Good v t shape support (fun _ => none) := by
    constructor <;> simp
  obtain ⟨g, assigned⟩ := run_good run empty
  refine ⟨g, fun i => ?_⟩
  obtain ⟨p, hp⟩ := assigned i (Or.inr (allAgents i))
  exact ⟨p, hp, g.floor i p hp, g.shaped i p hp, fun j q hq => by
    simpa [reserve, hp] using g.comparisons i j q hq⟩

/-- In particular a waiting cutter can value an already held piece *at*
the threshold. The bound supplied by the keep rule is weak. -/
theorem waiting_bound (g : Good v t shape support s) {i j p}
    (hi : s i = none) (hj : s j = some p) : v i p ≤ t i := by
  simpa [reserve, hi] using g.comparisons i j p hj

/-- Packing estimate with actual per-component division counts and remainders:
k occupied intervals leave at most k+1 components, the earlier holdings
cost at most k cutoffs, and subdivision leaves at most one cutoff per
component. Thus there are at least n full cutoffs, even allowing equality
in the remainder estimate. The mass identity uses the cutter's own scale. -/
theorem enough_portions (n k components : ℕ) (hk : k < n) (hc : components ≤ k + 1)
    (t held : ℝ) (ht : 0 < t) (hh : held ≤ k * t)
    (count : Fin components → ℕ) (rest : Fin components → ℝ)
    (hr : ∀ j, rest j ≤ t)
    (mass : 3 * (n : ℝ) * t = held + ((∑ j, count j : ℕ) : ℝ) * t + ∑ j, rest j) :
    n ≤ ∑ j, count j := by
  have hrest : ∑ j, rest j ≤ (components : ℝ) * t := by
    calc
      ∑ j, rest j ≤ ∑ _j : Fin components, t := Finset.sum_le_sum (fun j _ => hr j)
      _ = (components : ℝ) * t := by simp
  by_contra! h
  have hn : k + (∑ j, count j) + components < 3 * n := by omega
  have hn' : (k : ℝ) + ((∑ j, count j : ℕ) : ℝ) + (components : ℝ) < 3 * (n : ℝ) := by
    exact_mod_cast hn
  have hlt := mul_lt_mul_of_pos_right hn' ht
  linarith only [mass, hh, hrest, hlt]

#print axioms completed_run
#print axioms waiting_bound
#print axioms enough_portions

end AzizMackenzie.Connected
