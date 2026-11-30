import MainRounds
import GapCount

namespace AzizMackenzie.MainSchedule
open Target Physical Main ResidueLift ExtractionMarks MeasuredExits Set MeasureTheory

private noncomputable def pick {α : Type*} (s : Finset α) : Option α :=
  if h : s.Nonempty then some h.choose else none

private theorem pick_mem {α} {s : Finset α} {x : α} (h : pick s = some x) : x∈s := by
  classical
  unfold pick at h
  split at h
  next yes => exact (Option.some.inj h) ▸ yes.choose_spec
  next => contradiction

private theorem pick_empty {α} {s : Finset α} (h : pick s = none) : s = ∅ := by
  classical
  unfold pick at h; split at h
  next => contradiction
  next no => exact Finset.not_nonempty_iff_eq_empty.mp no

abbrev Key (N n : ℕ) := Fin N × Fin n × Fin n

def bonus {N n} (base : Bases N n) (t : Key N n) : ℝ :=
  (familyJob base t.1 t.2.1).bonus t.2.2

noncomputable def gapLabels {N n} (f : ℝ) (base : Bases N n) (r : Table n) : Finset (Key N n) :=
  Finset.univ.filter fun t => t.2.1 ≠ t.2.2 ∧
    f^2 * amount t.2.2 r < bonus base t ∧ bonus base t < Real.sqrt f * amount t.2.2 r

noncomputable def gapPick {N n} (f : ℝ) (base : Bases N n) (r : Table n) :=
  pick (gapLabels f base r)

theorem picked_gap {N n} {f : ℝ} {base : Bases N n} {r : Table n} {t}
    (h : gapPick f base r = some t) :
    t.2.1 ≠ t.2.2 ∧ f^2 * amount t.2.2 r < bonus base t ∧
      bonus base t < Real.sqrt f * amount t.2.2 r := (Finset.mem_filter.mp (pick_mem h)).2

theorem no_gap {N n} {f : ℝ} {base : Bases N n} {r : Table n}
    (no : gapPick f base r = none) (nonneg : ∀ j k i, 0 ≤ (familyJob base j k).bonus i)
    (h0 : ∀ i, 0≤amount i r) :
    ∀ job ∈ familyJobs base, Clear f (fun i => amount i r) job := by
  intro job mem
  obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  intro i
  refine ⟨nonneg j k i,?_⟩
  by_cases same : k = i
  · subst i
    left; simp [familyJob]; exact mul_nonneg (sq_nonneg _) (h0 _)
  · by_contra! inside
    have member : (j,k,i) ∈ gapLabels f base r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same,inside⟩
    rw [pick_empty no] at member
    exact Finset.notMem_empty _ member

def gain {n} (s : State n) (i j : Fin n) := s.cash i i-s.cash i j
noncomputable def groups {n} (s : State n) : Finset (Finset (Fin n)) :=
  Finset.univ.powerset.filter fun D => D.Nonempty ∧ D.card<n ∧ dominated D (gain s) s.remaining=true
noncomputable def domPick {n} (s : State n) := pick (groups s)

theorem picked_dom {n} {s : State n} {D} (h : domPick s = some D) :
    D.Nonempty ∧ D.card<n ∧ dominated D (gain s) s.remaining=true :=
  (Finset.mem_filter.mp (pick_mem h)).2

theorem nonnegative_remaining {n} (v : Profile n) (i : Fin n) (r : Table n) (ok : Checked v r) :
    0 ≤ amount i r := by rw [value_area v i r ok.valid ok.ordered]; exact measureReal_nonneg

/-- If an agent values the residue at zero, its complement is an eligible
dominated family. Thus reaching extraction certifies positivity for all agents. -/
theorem strict_at_extraction {n} (hn : 2 ≤ n) (v : Profile n) (s : State n) {W}
    (ok : Good v W s) (none : domPick s = none) : ∀ i, 0 < amount i s.remaining := by
  classical
  intro i
  by_contra! nonpos
  have eq := le_antisymm nonpos (nonnegative_remaining v i _ ok.rest)
  let D := (Finset.univ : Finset (Fin n)).erase i
  have card : D.card = n-1 := by simp [D]
  have pop : D.Nonempty := Finset.card_pos.mp (by rw [card]; omega)
  have test : dominated D (gain s) s.remaining = true := by
    apply decide_eq_true
    intro a ha j hj
    have ai : a=i := by by_contra ne; exact ha (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    subst a
    rw [eq,gain,ok.cash,ok.cash]
    exact sub_nonneg.mpr (ok.fair i j)
  have yes : D∈groups s := Finset.mem_filter.mpr ⟨by simp,pop,by rw [card]; omega,test⟩
  rw [pick_empty none] at yes
  exact Finset.notMem_empty _ yes

theorem state_margin {n} (v : Profile n) {W s} (ok : Good v W s) (i j : Fin n) :
    gain s i j = (v.μ i).real (holdings s.cake i) - (v.μ i).real (holdings s.cake j) := by
  rw [gain,ok.cash,ok.cash]

end AzizMackenzie.MainSchedule

