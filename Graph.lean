import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-! # The GoLeft permutation graph

A vertex is a current holder. An edge points from an agent to the holder
whose offered prefix it can take. We record a directed cycle in *predecessor*
order, so the next vertex of the list points to the current one.
-/

open Function
open scoped BigOperators

namespace AzizMackenzie.Graph

variable {A K : Type*}

/-- A function on a finite inhabited set has a periodic orbit:
two of the iterates starting at the selected vertex coincide. -/
private theorem exists_periodic [Finite A] (f : A → A) (a : A) :
    ∃ x, x ∈ periodicPts f := by
  obtain ⟨m, n, heq, hne⟩ : ∃ m n, f^[m] a = f^[n] a ∧ m ≠ n := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] a)
  have per {s t : ℕ} (hlt : s < t) (h : f^[s] a = f^[t] a) :
      ∃ x, x ∈ periodicPts f := by
    refine ⟨f^[s] a, mk_mem_periodicPts (n := t - s) (by omega) ?_⟩
    change f^[t - s] (f^[s] a) = f^[s] a
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact h.symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact per h heq
  · exact per h heq.symm

/-- Claim on cycle existence in GoLeft. Existence of one incoming arc to
each unfinished vertex suffices. A cycle may consist of a self-loop.
Its nodup property is the distinctness required for simultaneous exchange. -/
theorem cycle_through_unfinished [Finite A] (T : Set A) (edge : A → A → Prop)
    (live : T.Nonempty) (incoming : ∀ v ∈ T, ∃ u, edge u v)
    (full : ∀ u ∈ T, ∀ v, v ∉ T → edge u v) :
    ∃ c : Cycle A, c.Nodup ∧ c.Chain (fun u v => edge v u) ∧ ∃ u ∈ c, u ∈ T := by
  classical
  obtain ⟨a, ha⟩ := live
  let pred (x : A) : A := if hx : x ∈ T then (incoming x hx).choose else a
  have hp (x : A) : edge (pred x) x := by
    by_cases hx : x ∈ T
    · simpa [pred, hx] using (incoming x hx).choose_spec
    · simpa [pred, hx] using full a ha x hx
  obtain ⟨x, hx⟩ := exists_periodic pred a
  refine ⟨periodicOrbit pred x, nodup_periodicOrbit, ?_, ?_⟩
  · apply (periodicOrbit_chain' _ hx).2
    intro n
    simpa only [iterate_succ_apply'] using hp (pred^[n] x)
  · by_cases h : x ∈ T
    · exact ⟨x, self_mem_periodicOrbit hx, h⟩
    · refine ⟨a, ?_, ha⟩
      simpa [pred, h] using iterate_mem_periodicOrbit hx 1

/-- In predecessor order a label changes hands from a vertex to its next
vertex. Extending this rotation by the identity gives an actual bijection
of all agents, including those outside the cycle. -/
noncomputable def rotation (c : Cycle A) (distinct : c.Nodup) : Equiv.Perm A := by
  classical
  exact {
    toFun := fun i => if hi : i ∈ c then c.next distinct i hi else i
    invFun := fun i => if hi : i ∈ c then c.prev distinct i hi else i
    left_inv := by
      intro i
      by_cases hi : i ∈ c
      · simp [hi, c.next_mem distinct i hi, c.prev_next]
      · simp [hi]
    right_inv := by
      intro i
      by_cases hi : i ∈ c
      · simp [hi, c.prev_mem distinct i hi, c.next_prev]
      · simp [hi]
  }

open scoped Classical in
theorem rotation_on_cycle (c : Cycle A) (distinct : c.Nodup)
    (i : A) (hi : i ∈ c) : rotation c distinct i = c.next distinct i hi := by
  classical
  simp [rotation, hi]

theorem rotation_outside (c : Cycle A) (distinct : c.Nodup)
    (i : A) (hi : i ∉ c) : rotation c distinct i = i := by
  classical
  simp [rotation, hi]

/-- Prefix counts and offers belong to labels. The bijection sends each
label to its current holder. -/
def unfinished (holder : K ≃ A) (rank : K → ℕ) (cap : ℕ) (i : A) : Prop :=
  rank (holder.symm i) < cap

def points (holder : K ≃ A) (rank : K → ℕ) (cap : ℕ) (offer : K → A)
    (i j : A) : Prop :=
  cap ≤ rank (holder.symm j) ∨ i = offer (holder.symm j)

/-- Transferring a label to a new holder transfers all its incoming edges,
and leaves its offered rank and extractor intact. -/
theorem transfer_edges (holder : K ≃ A) (exchange : A ≃ A) (rank : K → ℕ)
    (cap : ℕ) (offer : K → A) (i j : A) :
    points (holder.trans exchange) rank cap offer i (exchange j) ↔
      points holder rank cap offer i j := by simp [points]

theorem transfer_unfinished (holder : K ≃ A) (exchange : A ≃ A) (rank : K → ℕ)
    (cap : ℕ) (j : A) :
    unfinished (holder.trans exchange) rank cap (exchange j) ↔
      unfinished holder rank cap j := by simp [unfinished]

/-- Applied directly to the graph of current labels. No graph invariant is
required as an additional hypothesis. -/
theorem current_graph_cycle [Finite A] (holder : K ≃ A) (rank : K → ℕ)
    (cap : ℕ) (offer : K → A) (k : K) (live : rank k < cap) :
    ∃ c : Cycle A, c.Nodup ∧ c.Chain (fun u v => points holder rank cap offer v u) ∧
      ∃ u ∈ c, unfinished holder rank cap u := by
  apply cycle_through_unfinished {u | unfinished holder rank cap u} _
  · exact ⟨holder k, by simpa [unfinished] using live⟩
  · intro v _
    exact ⟨offer (holder.symm v), Or.inr rfl⟩
  · intro u _ v hv
    exact Or.inl (Nat.le_of_not_gt hv)

/-- If a nonowner declined to extract on a label, that label can never have
n−1 attachments. Consequently the continuing loop still has an unfinished
vertex, even after all available strips on this particular label are used. -/
theorem unfinished_of_nonextractor [Fintype A] [DecidableEq A]
    (holder : K ≃ A) (rank : K → ℕ) (k : K) (extractors : Finset A)
    (owner other : A) (different : other ≠ owner) (noOwn : owner ∉ extractors)
    (absent : other ∉ extractors) (within : rank k ≤ extractors.card) :
    unfinished holder rank (Fintype.card A - 1) (holder k) := by
  have sub : extractors ⊆ Finset.univ.erase owner := by
    intro a ha
    apply Finset.mem_erase.mpr
    exact ⟨fun h => noOwn (h ▸ ha), Finset.mem_univ a⟩
  have proper : extractors ⊂ Finset.univ.erase owner := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
    intro h
    exact absent (h.symm ▸ Finset.mem_erase.mpr ⟨different, Finset.mem_univ other⟩)
  have bound := within.trans_lt (Finset.card_lt_card proper)
  simpa [unfinished, Finset.card_erase_of_mem] using bound

/-- In a continuing iteration exactly one label is advanced. Summing over
labels bounds the number of attachments in any run, regardless of which
offered cycle or label is selected. -/
theorem attachment_count [Fintype K] [DecidableEq K] (rank : ℕ → K → ℕ)
    (chosen : ℕ → K) (steps cap : ℕ)
    (advance : ∀ t < steps, ∀ k,
      rank (t + 1) k = rank t k + if k = chosen t then 1 else 0)
    (bounded : ∀ k, rank steps k ≤ cap) :
    steps ≤ Fintype.card K * cap := by
  have growth (t : ℕ) (ht : t ≤ steps) : t ≤ ∑ k, rank t k := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hlt : t < steps := ht
      have hs : (∑ k, rank (t+1) k) = (∑ k, rank t k) + 1 := by
        simp only [advance t hlt, Finset.sum_add_distrib]
        simp
      rw [hs]
      exact Nat.succ_le_succ (ih hlt.le)
  calc
    steps ≤ ∑ k, rank steps k := growth steps le_rfl
    _ ≤ ∑ _k : K, cap := Finset.sum_le_sum (fun k _ => bounded k)
    _ = Fintype.card K * cap := by simp

#print axioms current_graph_cycle
#print axioms attachment_count
end AzizMackenzie.Graph
