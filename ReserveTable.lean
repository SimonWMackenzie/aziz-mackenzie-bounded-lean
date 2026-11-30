import Reserve
import Mathlib.Tactic

/-! GoLeft's reserve proof on a finite table of actual snapshot values.
The same table is used throughout a sequence. Only the set of rows still
in use, the attachment depths, and the physical gain bank change.
A move specifies a partition, the prefixes actually held when rows are
discarded, and an envy-free division of the second pool. -/

noncomputable section
namespace AzizMackenzie.GoLeftReserve

structure ValueTable (J K : Type*) where
  families : Finset K
  last : K → ℕ
  observerRank : K → ℕ
  comparatorRank : K → ℕ
  strips : J → K → ℕ → ℝ
  bonus : J → K → ℝ
  mono : ∀ j k, Monotone (strips j k)
  initially : ∀ j k, strips j k 0 ≤ bonus j k
  paid_at_own_mark : ∀ j k n, n ≤ last k → observerRank k ≤ n → bonus j k ≤ strips j k n
  below_own_mark : ∀ j k n, n ≤ last k → n ≤ observerRank k → strips j k n ≤ bonus j k

structure TableState (J K : Type*) where
  working : Finset J
  depth : K → ℕ
  frozenGap : ℝ

namespace ValueTable
variable {J K : Type*} (v : ValueTable J K)

def charge (depth : K → ℕ) (j : J) (k : K) : ℝ :=
  liability (v.strips j k) (v.bonus j k) (depth k) (v.comparatorRank k)

def rowCharge (depth : K → ℕ) (j : J) : ℝ :=
  v.families.sum (v.charge depth j)

def account (s : TableState J K) : Account :=
  ⟨s.frozenGap, s.working.sum (v.rowCharge s.depth)⟩

theorem initially_solvent (working : Finset J) :
    let start : TableState J K := ⟨working, fun _ => 0, 0⟩
    (v.account start).reserve ≤ (v.account start).frozenGap := by
  dsimp [account]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  exact at_launch _ _ _ (v.initially j k)

end ValueTable

/-- The unselected labels keep their depths. Each frozen row records the
holder's actual label and prefix, plus the observer's physical advantage.
The values 'shares p' are all evaluated by this same observer. -/
structure TableMove {J K : Type*} [DecidableEq J] [DecidableEq K]
    (v : ValueTable J K) (x y : TableState J K) where
  label : K
  active : label ∈ v.families
  available : x.depth label + 1 ≤ v.last label
  nextDepth : ∀ k, y.depth k = if k = label then x.depth k + 1 else x.depth k
  firstSet : Finset J
  secondSet : Finset J
  partition : x.working = firstSet ∪ (secondSet ∪ y.working)
  disjointFirst : Disjoint firstSet (secondSet ∪ y.working)
  disjointSecond : Disjoint secondSet y.working
  occupied : J → K
  occupied_mem : ∀ j, occupied j ∈ v.families
  cutoff : J → ℕ
  cutoff_ok : ∀ j, cutoff j ≤ min (x.depth (occupied j)) (v.comparatorRank (occupied j))
  physicalGain : J → ℝ
  observed : ∀ j, v.bonus j (occupied j) - v.strips j (occupied j) (cutoff j) ≤ physicalGain j
  current_holder : v.comparatorRank label = x.depth label → ∀ j, occupied j = label
  observerFirst : Finset J
  first_subset : observerFirst ⊆ firstSet
  first_quota : x.depth label < v.observerRank label →
    (secondSet ∪ y.working).card ≤ observerFirst.card
  first_highest : x.depth label < v.observerRank label →
    ∀ u ∈ secondSet ∪ y.working, ∀ t ∈ observerFirst,
      v.bonus u label - v.strips u label (x.depth label) ≤
        v.bonus t label - v.strips t label (x.depth label)
  observerSecond : Finset J
  second_subset : observerSecond ⊆ secondSet
  second_quota : v.observerRank label ≤ x.depth label →
    (x.depth label + 1) * y.working.card ≤ observerSecond.card
  second_highest : v.observerRank label ≤ x.depth label →
    ∀ u ∈ y.working, ∀ t ∈ observerSecond,
      v.strips u label (x.depth label+1) - v.strips u label (x.depth label) ≤
        v.strips t label (x.depth label+1) - v.strips t label (x.depth label)
  shares : ℕ → ℝ
  share_nonneg : ∀ p, 0 ≤ shares p
  division : (Finset.range (x.depth label+1)).sum shares =
    secondSet.sum (fun j => v.strips j label (x.depth label+1) - v.strips j label (x.depth label))
  fair : v.observerRank label ≤ x.depth label → ∀ p ≤ x.depth label,
    shares p ≤ shares (v.observerRank label)
  settlement : y.frozenGap = x.frozenGap + (firstSet.sum physicalGain + secondSet.sum physicalGain) +
    (if v.observerRank label ≤ x.depth label then shares (v.observerRank label) else 0) -
    (if v.comparatorRank label ≤ x.depth label then shares (v.comparatorRank label) else 0)

namespace TableMove

variable {J K : Type*} [DecidableEq J] [DecidableEq K]
  {v : ValueTable J K} {x y : TableState J K} (m : TableMove v x y)

def row (j : J) : FrozenRow K where
  families := v.families
  occupied := m.occupied j
  membership := m.occupied_mem j
  stripValue := v.strips j
  mono := v.mono j
  bonus := v.bonus j
  level := x.depth
  targetRank := v.comparatorRank
  cutoff := m.cutoff j
  allowed := m.cutoff_ok j
  actualGap := m.physicalGain j
  valuation := m.observed j

def round : AttachmentRound J where
  oldRank := x.depth m.label
  observer := v.observerRank m.label
  target := v.comparatorRank m.label
  stripValue := fun j => v.strips j m.label
  bonus := fun j => v.bonus j m.label
  discard₁ := m.firstSet
  discard₂ := m.secondSet
  keep := y.working
  frozen := fun j => (m.row j).credit
  ownPayment := if v.observerRank m.label ≤ x.depth m.label then m.shares (v.observerRank m.label) else 0
  targetPayment := if v.comparatorRank m.label ≤ x.depth m.label then m.shares (v.comparatorRank m.label) else 0

/-- Derive the five-case attachment hypotheses from the actual quotas,
ranked values of the chosen rows, the observer's value table, and the
nonnegative envy-free sharing of the pooled strips. -/
theorem legal : m.round.Conditions := by
  classical
  have mono (j : J) : Monotone (m.round.stripValue j) := v.mono j m.label
  have w0 (j : J) : 0 ≤ m.round.strip j := sub_nonneg.mpr (mono j (Nat.le_succ _))
  have oldpay (p : ℕ) (h : p ≤ x.depth m.label) :
      m.shares p ≤ m.secondSet.sum m.round.strip := by
    change _ ≤ m.secondSet.sum (fun j => v.strips j m.label (x.depth m.label+1) -
      v.strips j m.label (x.depth m.label))
    rw [← m.division]
    exact Finset.single_le_sum (fun p _ => m.share_nonneg p) (Finset.mem_range.mpr (by omega))
  refine ⟨mono, ?_, ?_, fun j => (m.row j).nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h j
    exact v.paid_at_own_mark j m.label (x.depth m.label) ((Nat.le_succ _).trans m.available) h
  · intro h j
    exact v.below_own_mark j m.label _ m.available h
  · intro j
    exact (m.row j).covers_buffer m.label m.active
  · intro h j
    have hh := (m.row j).holder_margin
    change v.bonus j (m.occupied j) - v.strips j (m.occupied j) (x.depth (m.occupied j)) ≤ _ at hh
    rwa [m.current_holder h j] at hh
  · intro h
    apply phase_one_from_order m.round m.observerFirst m.first_subset m.disjointSecond
    · intro j
      apply sub_nonneg.mpr
      exact v.below_own_mark j m.label _ ((Nat.le_succ _).trans m.available) (Nat.le_of_lt h)
    · exact m.first_highest h
    · exact m.first_quota h
  · dsimp [round]
    split
    · exact m.share_nonneg _
    · exact le_rfl
  · intro h
    dsimp [round] at h ⊢
    simp [Nat.not_le.mpr h]
  · change (if v.comparatorRank m.label ≤ x.depth m.label then _ else _) ≤ _
    split
    · exact oldpay _ ‹_›
    · exact Finset.sum_nonneg fun j _ => w0 j
  · intro hi ha
    change v.observerRank m.label ≤ x.depth m.label at hi
    change v.comparatorRank m.label ≤ x.depth m.label at ha
    simpa [round, hi, ha] using (m.fair hi _ ha)
  · intro hi
    change v.observerRank m.label ≤ x.depth m.label at hi
    apply phase_two_from_order m.round m.observerSecond (x.depth m.label+1) (Nat.succ_pos _) m.second_subset
      mono (m.second_highest hi) (m.second_quota hi)
    change m.secondSet.sum (fun j => v.strips j m.label (x.depth m.label+1) -
      v.strips j m.label (x.depth m.label)) ≤ (↑(x.depth m.label + 1) : ℝ) *
        (if v.observerRank m.label ≤ x.depth m.label then _ else _)
    rw [← m.division, if_pos hi]
    calc
      _ ≤ (Finset.range (x.depth m.label+1)).sum (fun _ => m.shares (v.observerRank m.label)) :=
        Finset.sum_le_sum fun p hp => m.fair hi p (Nat.le_of_lt_succ (Finset.mem_range.mp hp))
      _ = _ := by simp

/-- Algebraic ledger identities follow from the explicit disjoint partition
of the old working set, the single changed family, and physical gains on
the frozen allocations. -/
def flow : Transition m.round (v.account x) (v.account y) := by
  classical
  let other := fun j => (v.families.erase m.label).sum (v.charge x.depth j)
  let survivors := y.working.sum other
  let removed := m.firstSet.sum (v.rowCharge x.depth) + m.secondSet.sum (v.rowCharge x.depth)
  let gain := m.firstSet.sum m.physicalGain + m.secondSet.sum m.physicalGain
  have rows₀ (j : J) : v.rowCharge x.depth j = m.round.before j + other j :=
    (Finset.add_sum_erase _ _ m.active).symm
  have rows₁ (j : J) : v.rowCharge y.depth j = m.round.after j + other j := by
    have he (k : K) (hk : k ∈ v.families.erase m.label) : v.charge y.depth j k = v.charge x.depth j k := by
      simp [ValueTable.charge, m.nextDepth, (Finset.mem_erase.mp hk).1]
    calc
      _ = v.charge y.depth j m.label + (v.families.erase m.label).sum (v.charge y.depth j) :=
        (Finset.add_sum_erase _ _ m.active).symm
      _ = _ := by
        have hselected : v.charge y.depth j m.label = m.round.after j := by
          simp [ValueTable.charge, round, AttachmentRound.after, m.nextDepth]
        rw [hselected]
        exact congrArg (_ + ·) (Finset.sum_congr rfl he)
  have hsurv₀ : y.working.sum (v.rowCharge x.depth) = y.working.sum m.round.before + survivors := by
    change _ = _ + y.working.sum other
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => rows₀ j)
  have hsurv₁ : y.working.sum (v.rowCharge y.depth) = y.working.sum m.round.after + survivors := by
    change _ = _ + y.working.sum other
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => rows₁ j)
  refine ⟨survivors, removed, gain, ?_, hsurv₁, ?_, m.settlement⟩
  · change x.working.sum (v.rowCharge x.depth) = _ + survivors + removed
    rw [m.partition, Finset.sum_union m.disjointFirst, Finset.sum_union m.disjointSecond, hsurv₀]
    unfold removed
    change _ = y.working.sum m.round.before + survivors + _
    ring
  · change m.firstSet.sum (fun j => m.physicalGain j + v.rowCharge x.depth j) +
        m.secondSet.sum (fun j => m.physicalGain j + v.rowCharge x.depth j) = removed + gain
    unfold removed gain
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    ring

include m in
theorem preserves (old : (v.account x).reserve ≤ x.frozenGap) :
    (v.account y).reserve ≤ y.frozenGap :=
  transition_solvent m.legal m.flow old

end TableMove

/-- From actual empty initial banks and zero attachment depths,
GoLeft owns enough frozen physical advantage to pay all live liabilities
after *every* sequence of legal, adaptively selected table operations. -/
theorem table_run_solvent {J K : Type*} [DecidableEq J] [DecidableEq K]
    (v : ValueTable J K) (s : ℕ → TableState J K) (steps : ℕ)
    (start : s 0 = ⟨(s 0).working, fun _ => 0, 0⟩)
    (moves : ∀ t < steps, TableMove v (s t) (s (t+1))) :
    (v.account (s steps)).reserve ≤ (s steps).frozenGap := by
  induction steps with
  | zero =>
    nth_rw 1 [start]
    have h0 := congrArg TableState.frozenGap start
    simpa only [h0] using (v.initially_solvent (s 0).working)
  | succ n ih =>
    exact (moves n (by omega)).preserves (ih (fun t ht => moves t (by omega)))


/-- Discharge the reserve on the final allocative rows. All hypotheses concern
the actual assigned prefix, the whole family's physical value, and the same
preference table used throughout the run. -/
theorem table_run_envy_free {J K : Type*} [DecidableEq J] [DecidableEq K]
    (v : ValueTable J K) (s : ℕ → TableState J K) (steps : ℕ)
    (start : s 0 = ⟨(s 0).working, fun _ => 0, 0⟩)
    (moves : ∀ t < steps, TableMove v (s t) (s (t+1)))
    (occupied : J → K) (hm : ∀ j ∈ (s steps).working, occupied j ∈ v.families)
    (cutoff : J → ℕ) (actualGap : J → ℝ)
    (permitted : ∀ j ∈ (s steps).working,
      cutoff j ≤ min ((s steps).depth (occupied j)) (v.comparatorRank (occupied j)))
    (physical : ∀ j ∈ (s steps).working,
      v.bonus j (occupied j) - v.strips j (occupied j) (cutoff j) ≤ actualGap j) :
    0 ≤ (s steps).frozenGap + (s steps).working.sum actualGap := by
  apply final_gap (s steps).working actualGap (v.rowCharge (s steps).depth) (v.account (s steps))
    (table_run_solvent v s steps start moves) rfl
  intro j hj
  let row : FrozenRow K :=
    ⟨v.families, occupied j, hm j hj, v.strips j, v.mono j, v.bonus j,
      (s steps).depth, v.comparatorRank, cutoff j, permitted j hj, actualGap j, physical j hj⟩
  exact row.nonneg

end AzizMackenzie.GoLeftReserve

