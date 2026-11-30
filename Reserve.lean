import Liabilities
import GoLeftSums
import Mathlib.Tactic

/-! The two discard phases of GoLeft. All values are from the perspective of
a fixed observer comparing the share of a fixed other agent. All snapshots
and all piece families can contribute to the comparison. -/
noncomputable section
namespace AzizMackenzie.GoLeftReserve

/-- On the selected family, rank zero is the original recipient and positive
ranks are successive extractors. A nonextractor has a rank past the last
attachment. 'frozen' is the physical difference on each discarded snapshot
plus the release of its previous reserves across all families. -/
structure AttachmentRound (J : Type*) where
  oldRank : ℕ
  observer : ℕ
  target : ℕ
  stripValue : J → ℕ → ℝ
  bonus : J → ℝ
  discard₁ : Finset J
  discard₂ : Finset J
  keep : Finset J
  frozen : J → ℝ
  ownPayment : ℝ
  targetPayment : ℝ

namespace AttachmentRound
variable {J : Type*} (s : AttachmentRound J)

def before (j : J) := liability (s.stripValue j) (s.bonus j) s.oldRank s.target
def after (j : J) := liability (s.stripValue j) (s.bonus j) (s.oldRank+1) s.target
def strip (j : J) := s.stripValue j (s.oldRank+1) - s.stripValue j s.oldRank
def margin (j : J) := s.bonus j - s.stripValue j s.oldRank

/-- Value facts about the prefixes, the payments of the recursive sharing
call, and the selections of highest value in the two discard phases.
The first phase takes snapshots of largest unspent advantage, and the
second takes snapshots with largest strip value. See the separate
GoLeftSums proofs of these selection estimates. -/
structure Conditions : Prop where
  mono : ∀ j, Monotone (s.stripValue j)
  oldTrim : s.observer ≤ s.oldRank → ∀ j, s.bonus j ≤ s.stripValue j s.oldRank
  futureTrim : s.oldRank < s.observer → ∀ j, s.stripValue j (s.oldRank+1) ≤ s.bonus j
  frozen_nonneg : ∀ j, 0 ≤ s.frozen j
  buffer_available : ∀ j, buffer (s.stripValue j) (s.bonus j) s.oldRank s.target ≤ s.frozen j
  current_holder : s.target = s.oldRank → ∀ j, s.margin j ≤ s.frozen j
  first_selection : s.oldRank < s.observer →
    s.discard₂.sum s.margin + s.keep.sum s.margin ≤ s.discard₁.sum s.margin
  share_nonneg : 0 ≤ s.ownPayment
  recipient_absent : s.oldRank < s.target → s.targetPayment = 0
  payment_cap : s.targetPayment ≤ s.discard₂.sum s.strip
  shared_envy_free : s.observer ≤ s.oldRank → s.target ≤ s.oldRank →
    s.targetPayment ≤ s.ownPayment
  second_selection : s.observer ≤ s.oldRank → s.keep.sum s.strip ≤ s.ownPayment

/-- Old reserves on the surviving snapshots plus credit from the discarded
ones and the recursive allocation cover every new reserve. This proves
the transition in the five rank cases, including the stage in which the
comparator is still the current holder and first needs a reserve. -/
theorem attachment_step (h : s.Conditions) :
    s.keep.sum s.after ≤ s.keep.sum s.before + s.discard₁.sum s.frozen +
      s.discard₂.sum s.frozen + s.ownPayment - s.targetPayment := by
  have c₁ : 0 ≤ s.discard₁.sum s.frozen := Finset.sum_nonneg fun j _ => h.frozen_nonneg j
  have c₂ : 0 ≤ s.discard₂.sum s.frozen := Finset.sum_nonneg fun j _ => h.frozen_nonneg j
  have wp (j : J) : 0 ≤ s.strip j := sub_nonneg.mpr ((h.mono j) (Nat.le_succ _))
  by_cases old : s.observer ≤ s.oldRank
  · by_cases past : s.target ≤ s.oldRank
    · have hold : s.keep.sum s.after = s.keep.sum s.before := by
        apply Finset.sum_congr rfl
        intro j _
        exact past_past (s.stripValue j) (s.bonus j) (h.mono j) (h.oldTrim old j) past
      linarith [h.shared_envy_free old past]
    · have hf := Nat.lt_of_not_ge past
      have hold : s.keep.sum s.after = s.keep.sum s.before + s.keep.sum s.strip := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact past_future (s.stripValue j) (s.bonus j) (h.mono j) (h.oldTrim old j) hf
      linarith [h.recipient_absent hf, h.second_selection old]
  · have ahead := Nat.lt_of_not_ge old
    by_cases futureTarget : s.oldRank < s.target
    · have eqs (j : J) : s.after j = s.before j := by
        obtain ⟨h₁,h₂⟩ := future_future (s.stripValue j) (s.bonus j) (h.mono j)
          (h.futureTrim ahead j) futureTarget
        exact h₂.trans h₁.symm
      have hs : s.keep.sum s.after = s.keep.sum s.before :=
        Finset.sum_congr rfl (fun j _ => eqs j)
      linarith [h.recipient_absent futureTarget, h.share_nonneg]
    · by_cases earlier : s.target < s.oldRank
      · have one : s.keep.sum s.after ≤ s.keep.sum s.before := by
          apply Finset.sum_le_sum
          intro j _
          have he := (future_past (s.stripValue j) (s.bonus j) (h.mono j)
            (h.futureTrim ahead j) earlier).1
          change s.after j = s.before j - s.strip j at he
          linarith [wp j]
        have two : s.discard₂.sum s.strip ≤ s.discard₂.sum s.frozen := by
          apply Finset.sum_le_sum
          intro j _
          exact ((future_past (s.stripValue j) (s.bonus j) (h.mono j)
            (h.futureTrim ahead j) earlier).2).trans (h.buffer_available j)
        linarith [h.payment_cap, h.share_nonneg]
      · have same : s.target = s.oldRank := by omega
        have base (j : J) : s.before j = 0 := by
          unfold before
          rw [same]
          exact (future_holder (s.stripValue j) (s.bonus j) (h.mono j)
            (h.futureTrim ahead j)).1
        have zero : s.keep.sum s.before = 0 := Finset.sum_eq_zero fun j _ => base j
        have keepCap : s.keep.sum s.after ≤ s.keep.sum s.margin := by
          apply Finset.sum_le_sum
          intro j _
          have he : s.after j = s.bonus j - s.stripValue j (s.oldRank+1) := by
            unfold after
            rw [same]
            exact (future_holder (s.stripValue j) (s.bonus j) (h.mono j)
              (h.futureTrim ahead j)).2
          rw [he]
          exact sub_le_sub_left ((h.mono j) (Nat.le_succ _)) _
        have poolCap : s.discard₂.sum s.strip ≤ s.discard₂.sum s.margin := by
          apply Finset.sum_le_sum
          intro j _
          exact sub_le_sub_right (h.futureTrim ahead j) _
        have saved : s.discard₁.sum s.margin ≤ s.discard₁.sum s.frozen :=
          Finset.sum_le_sum fun j _ => h.current_holder same j
        linarith [h.first_selection ahead, h.share_nonneg, h.payment_cap]

end AttachmentRound

/-- The physical gap on frozen snapshots and recursive allocations, and the
sum of all live liabilities (over all surviving snapshots and families). -/
structure Account where
  frozenGap : ℝ
  reserve : ℝ

/-- Cash-flow identities with the actual allocation values and the
unchanged liabilities of the other families. The gain on freezing
includes the releases of liabilities on every deleted family. -/
structure Transition {J : Type*} (s : AttachmentRound J) (x y : Account) where
  otherSurvivors : ℝ
  removedReserves : ℝ
  frozenAllocationGain : ℝ
  before : x.reserve = s.keep.sum s.before + otherSurvivors + removedReserves
  after : y.reserve = s.keep.sum s.after + otherSurvivors
  deleted : s.discard₁.sum s.frozen + s.discard₂.sum s.frozen =
    removedReserves + frozenAllocationGain
  payments : y.frozenGap = x.frozenGap + frozenAllocationGain + s.ownPayment - s.targetPayment

theorem transition_solvent {J : Type*} {s : AttachmentRound J} {x y : Account}
    (conditions : s.Conditions) (t : Transition s x y) (old : x.reserve ≤ x.frozenGap) :
    y.reserve ≤ y.frozenGap := by
  linarith [s.attachment_step conditions, t.before, t.after, t.deleted, t.payments]

/-- Induction over an arbitrary finite list of attachment and discard stages;
their order and the chosen family may vary by stage. -/
theorem all_stages_solvent {J : Type*} (states : ℕ → Account)
    (rounds : ℕ → AttachmentRound J) (steps : ℕ)
    (init : (states 0).reserve ≤ (states 0).frozenGap)
    (legal : ∀ t < steps, (rounds t).Conditions)
    (flow : ∀ t < steps, Transition (rounds t) (states t) (states (t+1))) :
    (states steps).reserve ≤ (states steps).frozenGap := by
  induction steps with
  | zero => exact init
  | succ k ih =>
    apply transition_solvent (legal k (by omega)) (flow k (by omega))
    exact ih (fun t ht => legal t (by omega)) (fun t ht => flow t (by omega))

/-- On closing the remaining snapshots, a nonnegative credit (physical
gap plus released liabilities) for each suffices for final physical
envy-freeness. The hypothesis on each row follows from the freeze bound
in Liabilities for the family actually occupied by the comparator. -/
theorem final_gap {J : Type*} (rows : Finset J) (phys liab : J → ℝ) (x : Account)
    (paid : x.reserve ≤ x.frozenGap) (total : x.reserve = rows.sum liab)
    (freeze : ∀ j ∈ rows, 0 ≤ phys j + liab j) :
    0 ≤ x.frozenGap + rows.sum phys := by
  have hf := Finset.sum_nonneg freeze
  rw [Finset.sum_add_distrib] at hf
  linarith


/-- Evidence for a physical row when its current holdings are frozen: one
family is assigned to the comparator and the prefix it receives is recorded.
The observer's actual own value is at least its reference value, so a
strict improvement can only increase the frozen gap. -/
structure FrozenRow (K : Type*) where
  families : Finset K
  occupied : K
  membership : occupied ∈ families
  stripValue : K → ℕ → ℝ
  mono : ∀ k, Monotone (stripValue k)
  bonus : K → ℝ
  level : K → ℕ
  targetRank : K → ℕ
  cutoff : ℕ
  allowed : cutoff ≤ min (level occupied) (targetRank occupied)
  actualGap : ℝ
  valuation : bonus occupied - stripValue occupied cutoff ≤ actualGap

namespace FrozenRow
variable {K : Type*} (r : FrozenRow K)

def released : ℝ := r.families.sum fun k =>
    liability (r.stripValue k) (r.bonus k) (r.level k) (r.targetRank k)
def credit : ℝ := r.actualGap + r.released

/-- In every family the buffer is available. On the comparator's actual
family one may additionally spend its positive physical advantage. -/
theorem available (k : K) (hk : k ∈ r.families) :
    buffer (r.stripValue k) (r.bonus k) (r.level k) (r.targetRank k) +
      max (r.bonus r.occupied - r.stripValue r.occupied r.cutoff) 0 ≤ r.credit := by
  classical
  have hl := freeze_credit r.families r.membership r.stripValue r.bonus
    r.level r.targetRank (r.mono r.occupied) r.allowed
  have hb : buffer (r.stripValue k) (r.bonus k) (r.level k) (r.targetRank k) ≤
      r.families.sum (fun j => buffer (r.stripValue j) (r.bonus j) (r.level j) (r.targetRank j)) :=
    Finset.single_le_sum (f := fun j => buffer (r.stripValue j) (r.bonus j) (r.level j)
      (r.targetRank j)) (fun j _ => buffer_nonneg ..) hk
  change _ ≤ r.actualGap + r.families.sum _
  linarith [r.valuation]

theorem nonneg : 0 ≤ r.credit := by
  have hh := r.available r.occupied r.membership
  have hb := buffer_nonneg (r.stripValue r.occupied) (r.bonus r.occupied)
    (r.level r.occupied) (r.targetRank r.occupied)
  linarith [le_max_right (r.bonus r.occupied - r.stripValue r.occupied r.cutoff) 0]

theorem covers_buffer (k : K) (hk : k ∈ r.families) :
    buffer (r.stripValue k) (r.bonus k) (r.level k) (r.targetRank k) ≤ r.credit := by
  linarith [r.available k hk, le_max_right (r.bonus r.occupied - r.stripValue r.occupied r.cutoff) 0]

theorem holder_margin : r.bonus r.occupied - r.stripValue r.occupied (r.level r.occupied) ≤ r.credit := by
  have ht := (r.mono r.occupied) (r.allowed.trans (min_le_left _ _))
  have hb := buffer_nonneg (r.stripValue r.occupied) (r.bonus r.occupied)
    (r.level r.occupied) (r.targetRank r.occupied)
  linarith [r.available r.occupied r.membership,
    le_max_left (r.bonus r.occupied - r.stripValue r.occupied r.cutoff) 0]

end FrozenRow

/-- The exact first-phase quota and the order in which snapshots were
selected imply the inequality used by the attachment proof, including the
later second-phase discards. -/
theorem phase_one_from_order {J : Type*} [DecidableEq J] (s : AttachmentRound J)
    (chosen : Finset J) (sub : chosen ⊆ s.discard₁) (parts : Disjoint s.discard₂ s.keep)
    (nonneg : ∀ j, 0 ≤ s.margin j)
    (top : ∀ x ∈ s.discard₂ ∪ s.keep, ∀ y ∈ chosen, s.margin x ≤ s.margin y)
    (size : (s.discard₂ ∪ s.keep).card ≤ chosen.card) :
    s.discard₂.sum s.margin + s.keep.sum s.margin ≤ s.discard₁.sum s.margin := by
  have h := AzizMackenzie.GoLeftSums.advantages_cover chosen (s.discard₂ ∪ s.keep)
    s.margin s.margin (fun j _ => nonneg j) (fun j _ => nonneg j)
    (fun _ _ => le_rfl) top size
  rw [Finset.sum_union parts] at h
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nonneg j))

/-- From the integer second-phase quota and proportionality of the
recursive sharing allocation, the observer's own payment covers every
retained copy of the strip. -/
theorem phase_two_from_order {J : Type*} (s : AttachmentRound J)
    (chosen : Finset J) (numPayees : ℕ) (hq : 0 < numPayees) (sub : chosen ⊆ s.discard₂)
    (mono : ∀ j, Monotone (s.stripValue j))
    (top : ∀ x ∈ s.keep, ∀ y ∈ chosen, s.strip x ≤ s.strip y)
    (size : numPayees * s.keep.card ≤ chosen.card)
    (propShare : s.discard₂.sum s.strip ≤ numPayees * s.ownPayment) :
    s.keep.sum s.strip ≤ s.ownPayment := by
  have pos (j : J) : 0 ≤ s.strip j := sub_nonneg.mpr (mono j (Nat.le_succ _))
  exact AzizMackenzie.GoLeftSums.share_covers chosen s.keep s.discard₂ numPayees
    s.strip hq sub (fun j _ => pos j) (fun j _ => pos j) top size _ propShare

end AzizMackenzie.GoLeftReserve

