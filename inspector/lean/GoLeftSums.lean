import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Selecting snapshots of largest value

The two attachment phases discard snapshots of largest value for each
selecting agent. These results concern one selection and all snapshots
left after the phase, including the possibility of tied values.
-/
namespace AzizMackenzie.GoLeftSums

variable {S : Type*}

/-- Any feasible integer quota can be met by selecting highest-value
snapshots. Equal values may be resolved arbitrarily. -/
theorem exists_top (w : S → ℝ) (pool : Finset S) (quota : ℕ)
    (fits : quota ≤ pool.card) :
    ∃ selected : Finset S, selected ⊆ pool ∧ selected.card = quota ∧
      ∀ x ∈ pool, x ∉ selected → ∀ y ∈ selected, w x ≤ w y := by
  classical
  induction quota generalizing pool with
  | zero => exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
  | succ q ih =>
    have hpos : 0 < pool.card := by omega
    obtain ⟨b, hb, best⟩ := pool.exists_max_image w (Finset.card_pos.mp hpos)
    have hq : q ≤ (pool.erase b).card := by
      rw [Finset.card_erase_of_mem hb]
      omega
    obtain ⟨rest, hrest, hcard, htop⟩ := ih (pool.erase b) hq
    have nb : b ∉ rest := fun h => (Finset.notMem_erase b pool) (hrest h)
    refine ⟨insert b rest, ?_, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hb
      · exact Finset.mem_of_mem_erase (hrest ha)
    · rw [Finset.card_insert_of_notMem nb, hcard]
    · intro x hx nx y hy
      have xb : x ≠ b := fun h => nx (Finset.mem_insert.mpr (Or.inl h))
      have xr : x ∉ rest := fun h => nx (Finset.mem_insert.mpr (Or.inr h))
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact best x hx
      · exact htop x (Finset.mem_erase.mpr ⟨xb, hx⟩) xr y hy

/-- For a whole sequence of selectors, each works on the remaining pool.
Every selection has its prescribed size, selections are mutually disjoint,
and every selected snapshot outranks every final survivor according to the
weight function of the agent who selected it. -/
theorem successive_top (pool : Finset S) (requests : List (ℕ × (S → ℝ)))
    (fits : (requests.map Prod.fst).sum ≤ pool.card) :
    ∃ (picks : List (Finset S × (S → ℝ))) (keep : Finset S),
      keep ⊆ pool ∧ keep.card + (requests.map Prod.fst).sum = pool.card ∧
      picks.map (fun p => (p.1.card, p.2)) = requests ∧
      picks.Pairwise (fun p r => Disjoint p.1 r.1) ∧
      ∀ p ∈ picks, p.1 ⊆ pool ∧ Disjoint p.1 keep ∧
        ∀ x ∈ keep, ∀ y ∈ p.1, p.2 x ≤ p.2 y := by
  classical
  induction requests generalizing pool with
  | nil => exact ⟨[], pool, Finset.Subset.refl _, by simp, rfl, .nil, by simp⟩
  | cons req tail ih =>
    obtain ⟨q, w⟩ := req
    change q + (tail.map Prod.fst).sum ≤ pool.card at fits
    obtain ⟨grp, hg, sz, top⟩ := exists_top w pool q (by omega)
    have sizeDiff : (pool \ grp).card = pool.card - q := by
      rw [Finset.card_sdiff_of_subset hg, sz]
    obtain ⟨picks, keep, hkeep, hkCard, hpick, hpairs, hspec⟩ :=
      ih (pool \ grp) (by rw [sizeDiff]; omega)
    rw [sizeDiff] at hkCard
    refine ⟨(grp, w) :: picks, keep, fun _ hx => (Finset.mem_sdiff.mp (hkeep hx)).1,
      ?_, ?_, ?_, ?_⟩
    · change keep.card + (q + (tail.map Prod.fst).sum) = pool.card
      omega
    · simp only [List.map_cons, sz, hpick]
    · apply List.pairwise_cons.mpr
      refine ⟨?_, hpairs⟩
      intro p hp
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp ((hspec p hp).1 hy)).2 hx
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨hg, Finset.disjoint_left.mpr (fun _ hx hy =>
            (Finset.mem_sdiff.mp (hkeep hy)).2 hx), ?_⟩
        intro x hx y hy
        exact top x (Finset.mem_sdiff.mp (hkeep hx)).1 (Finset.mem_sdiff.mp (hkeep hx)).2 y hy
      · obtain ⟨sub, disj, best⟩ := hspec p hp
        exact ⟨fun _ hx => (Finset.mem_sdiff.mp (sub hx)).1, disj, best⟩
/-- If the agent selects at least q snapshots per retained snapshot, its
discarded total covers q times the retained total. In applications, every
retained snapshot was available when this agent selected. -/
theorem top_sum (selected retained : Finset S) (q : ℕ) (w : S → ℝ)
    (hnSel : ∀ x ∈ selected, 0 ≤ w x)
    (hnKeep : ∀ x ∈ retained, 0 ≤ w x)
    (top : ∀ x ∈ retained, ∀ y ∈ selected, w x ≤ w y)
    (count : q * retained.card ≤ selected.card) :
    (q : ℝ) * (∑ x ∈ retained, w x) ≤ ∑ y ∈ selected, w y := by
  classical
  by_cases h : retained.Nonempty
  · obtain ⟨x, hx, hmax⟩ := retained.exists_max_image w h
    have hlow : (∑ z ∈ retained, w z) ≤ retained.card * w x := by
      simpa using (Finset.sum_le_sum hmax)
    have hhigh : (selected.card : ℝ) * w x ≤ ∑ z ∈ selected, w z := by
      simpa using (Finset.sum_le_sum (top x hx))
    have hcount : (q : ℝ) * retained.card ≤ selected.card := by exact_mod_cast count
    calc
      (q : ℝ) * (∑ z ∈ retained, w z) ≤ q * (retained.card * w x) :=
        mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg q)
      _ = (q * (retained.card : ℝ)) * w x := (mul_assoc _ _ _).symm
      _ ≤ selected.card * w x := mul_le_mul_of_nonneg_right hcount (hnKeep x hx)
      _ ≤ ∑ z ∈ selected, w z := hhigh
  · have he : retained = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [he] using (Finset.sum_nonneg hnSel)

/-- First-phase comparison. In each retained snapshot, all potentially
reassigned extractions together are worth at most the agent's outstanding
advantage. The selected advantages pay for all those future extractions. -/
theorem advantages_cover (selected retained : Finset S) (adv attach : S → ℝ)
    (sel0 : ∀ x ∈ selected, 0 ≤ adv x)
    (keep0 : ∀ x ∈ retained, 0 ≤ adv x)
    (future : ∀ x ∈ retained, attach x ≤ adv x)
    (top : ∀ x ∈ retained, ∀ y ∈ selected, adv x ≤ adv y)
    (count : retained.card ≤ selected.card) :
    (∑ x ∈ retained, attach x) ≤ ∑ y ∈ selected, adv y := by
  calc
    (∑ x ∈ retained, attach x) ≤ ∑ x ∈ retained, adv x := Finset.sum_le_sum future
    _ ≤ ∑ y ∈ selected, adv y := by
      simpa using top_sum selected retained 1 adv sel0 keep0 top (by simpa using count)

/-- Second-phase comparison. A proportional share of the pooled
extractions pays for every retained attachment. The agent's own selection
is a subset of the pool shared by the recursive call. -/
theorem share_covers (selected retained pooled : Finset S) (q : ℕ) (value : S → ℝ)
    (hq : 0 < q) (part : selected ⊆ pooled) (pool0 : ∀ x ∈ pooled, 0 ≤ value x)
    (keep0 : ∀ x ∈ retained, 0 ≤ value x)
    (top : ∀ x ∈ retained, ∀ y ∈ selected, value x ≤ value y)
    (count : q * retained.card ≤ selected.card) (share : ℝ)
    (proportional : (∑ z ∈ pooled, value z) ≤ (q : ℝ) * share) :
    (∑ x ∈ retained, value x) ≤ share := by
  have one := top_sum selected retained q value (fun x hx => pool0 x (part hx)) keep0 top count
  have two : (∑ x ∈ selected, value x) ≤ ∑ x ∈ pooled, value x :=
    Finset.sum_le_sum_of_subset_of_nonneg part (fun x hx _ => pool0 x hx)
  have key := one.trans (two.trans proportional)
  exact le_of_mul_le_mul_left key (by exact_mod_cast hq : (0 : ℝ) < q)

end AzizMackenzie.GoLeftSums
