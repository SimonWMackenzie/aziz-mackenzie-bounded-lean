import ReserveTable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Physical snapshots and their GoLeft value tables. The original pieces and
the successive extracted strips are measurable subsets of a common cake. Their
values, the active holder's allocation, the prefix offered at a rank, and the
unassigned portion to return on freezing are defined directly from these sets. -/

noncomputable section
open MeasureTheory
namespace AzizMackenzie.GoLeftPhysical

variable {J A X : Type*} [MeasurableSpace X] [DecidableEq A]

/-- The strip numbered zero is the first extraction. A rank of zero receives
the base piece with an empty prefix. -/
def stripPrefix (s : ℕ → Set X) : ℕ → Set X
  | 0 => ∅
  | m+1 => stripPrefix s m ∪ s m

theorem mem_prefix (s : ℕ → Set X) (m : ℕ) (z : X) :
    z ∈ stripPrefix s m ↔ ∃ b < m, z ∈ s b := by
  induction m with
  | zero => simp [stripPrefix]
  | succ m ih =>
    change (z ∈ stripPrefix s m ∨ z ∈ s m) ↔ _
    rw [ih]
    constructor
    · rintro (⟨b,h,hz⟩|hz)
      · exact ⟨b, by omega, hz⟩
      · exact ⟨m, by omega, hz⟩
    · rintro ⟨b,h,hz⟩
      by_cases he : b = m
      · exact Or.inr (he ▸ hz)
      · exact Or.inl ⟨b, by omega, hz⟩

theorem prefix_mono (s : ℕ → Set X) : Monotone (stripPrefix s) := by
  intro b c h z hz
  rw [mem_prefix] at hz ⊢
  obtain ⟨a,ha,hz⟩ := hz
  exact ⟨a, by omega, hz⟩

theorem prefix_measurable {s : ℕ → Set X} (h : ∀ b, MeasurableSet (s b)) (m : ℕ) :
    MeasurableSet (stripPrefix s m) := by
  induction m with
  | zero => exact MeasurableSet.empty
  | succ m ih => exact ih.union (h m)

theorem prefix_disjoint_next {s : ℕ → Set X} (h : Pairwise (fun a b => Disjoint (s a) (s b))) (m : ℕ) :
    Disjoint (stripPrefix s m) (s m) := by
  apply Set.disjoint_left.mpr
  intro z hpre hz
  obtain ⟨b,hb,hin⟩ := (mem_prefix s m z).mp hpre
  exact (h hb.ne).notMem_of_mem_left hin hz

theorem next_eq_difference {s : ℕ → Set X} (h : Pairwise (fun a b => Disjoint (s a) (s b))) (m : ℕ) :
    s m = stripPrefix s (m+1) \ stripPrefix s m := by
  ext z
  constructor
  · intro hz
    exact ⟨Or.inr hz, fun hp => (prefix_disjoint_next h m).notMem_of_mem_left hp hz⟩
  · rintro ⟨(hp|hz),hn⟩
    · exact (hn hp).elim
    · exact hz

theorem prefix_value (μ : Measure X) [IsFiniteMeasure μ] {s : ℕ → Set X}
    (hd : Pairwise (fun a b => Disjoint (s a) (s b)))
    (hm : ∀ b, MeasurableSet (s b)) (m : ℕ) :
    μ.real (stripPrefix s m) = (Finset.range m).sum (fun b => μ.real (s b)) := by
  induction m with
  | zero => simp [stripPrefix]
  | succ m ih => rw [stripPrefix, measureReal_union (prefix_disjoint_next hd m) (hm m), ih, Finset.sum_range_succ]

structure Snapshots (J A X : Type*) [MeasurableSpace X] where
  base : J → A → Set X
  strip : J → A → ℕ → Set X
  extractors : A → List A
  no_owner : ∀ k, k ∉ extractors k
  distinct : ∀ k, (extractors k).Nodup
  base_meas : ∀ j k, MeasurableSet (base j k)
  strip_meas : ∀ j k b, MeasurableSet (strip j k b)
  strips_disjoint : ∀ j k, Pairwise (fun a b => Disjoint (strip j k a) (strip j k b))
  before_extraction : ∀ j k b, Disjoint (base j k) (strip j k b)

namespace Snapshots

variable (s : Snapshots J A X)

/-- The owner has rank zero; a nonextractor has rank one more than the
number of available strips. Empty physical strips are counted by rank. -/
def rank (k i : A) := if i = k then 0 else (s.extractors k).idxOf i + 1

def held (j : J) (k : A) (g : ℕ) : Set X := s.base j k ∪ stripPrefix (s.strip j k) g

theorem base_disjoint_prefix (j : J) (k : A) (g : ℕ) :
    Disjoint (s.base j k) (stripPrefix (s.strip j k) g) := by
  apply Set.disjoint_left.mpr
  intro z hbase hpre
  obtain ⟨b,_,hz⟩ := (mem_prefix _ _ _).mp hpre
  exact (s.before_extraction j k b).notMem_of_mem_left hbase hz

theorem held_value (μ : Measure X) [IsFiniteMeasure μ] (j : J) (k : A) (g : ℕ) :
    μ.real (s.held j k g) = μ.real (s.base j k) + μ.real (stripPrefix (s.strip j k) g) :=
  measureReal_union (s.base_disjoint_prefix j k g) (prefix_measurable (s.strip_meas j k) g)

/-- Freezing returns exactly those strips not owned by the holder. -/
def returned (j : J) (k : A) (g : ℕ) := stripPrefix (s.strip j k) (s.extractors k).length \ stripPrefix (s.strip j k) g

theorem freeze_partition (j : J) (k : A) (g : ℕ) (hg : g ≤ (s.extractors k).length) :
    Disjoint (s.held j k g) (s.returned j k g) ∧
      s.held j k g ∪ s.returned j k g = s.held j k (s.extractors k).length := by
  have inside := prefix_mono (s.strip j k) hg
  constructor
  · apply Set.disjoint_left.mpr
    rintro z (hz|hz) ⟨hfull,hout⟩
    · exact (s.base_disjoint_prefix j k _).notMem_of_mem_left hz hfull
    · exact hout hz
  · ext z
    constructor
    · rintro ((hz|hp)|⟨hfull,_⟩)
      · exact Or.inl hz
      · exact Or.inr (inside hp)
      · exact Or.inr hfull
    · rintro (hz|hz)
      · exact Or.inl (Or.inl hz)
      · by_cases h : z ∈ stripPrefix (s.strip j k) g
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨hz,h⟩

/-- Physical facts established by Core, the successful pass's prefix marks
and the smallness of the strips. The last bound compares one coarse per-strip
bound with the original nonextractor bonus. -/
structure Measured (s : Snapshots J A X) (μ : A → Measure X) where
  own_best : ∀ i j k, (μ i).real (s.base j k) ≤ (μ i).real (s.base j i)
  mark : ∀ i j k, i ∈ s.extractors k →
      (μ i).real (stripPrefix (s.strip j k) (s.rank k i)) =
        (μ i).real (s.base j i) - (μ i).real (s.base j k)
  ceiling : A → ℝ
  small : ∀ i j k b, b < (s.extractors k).length → (μ i).real (s.strip j k b) ≤ ceiling i
  large : ∀ i j k, i ≠ k → i ∉ s.extractors k →
      ((s.extractors k).length : ℝ) * ceiling i ≤ (μ i).real (s.base j i) - (μ i).real (s.base j k)

variable {μ : A → Measure X} [∀ i, IsFiniteMeasure (μ i)]

theorem own_prefix (h : s.Measured μ) (i : A) (j : J) (k : A)
    (avail : s.rank k i ≤ (s.extractors k).length) :
    (μ i).real (stripPrefix (s.strip j k) (s.rank k i)) =
      (μ i).real (s.base j i) - (μ i).real (s.base j k) := by
  by_cases eq : i = k
  · subst i; simp [rank, stripPrefix]
  · apply h.mark
    by_contra hno
    simp [rank, eq, List.idxOf_eq_length_iff.mpr hno] at avail

/-- A nonextractor's complete strip prefix is dominated by its original
bonus, deriving the remaining comparison in the reserve value table. -/
theorem no_mark (h : s.Measured μ) (i : A) (j : J) (k : A)
    (hne : i ≠ k) (ha : i ∉ s.extractors k) :
    (μ i).real (stripPrefix (s.strip j k) (s.extractors k).length) ≤
      (μ i).real (s.base j i) - (μ i).real (s.base j k) := by
  rw [prefix_value _ (s.strips_disjoint j k) (s.strip_meas j k)]
  calc
    _ ≤ (Finset.range (s.extractors k).length).sum (fun _ => h.ceiling i) :=
      Finset.sum_le_sum fun b hb => h.small i j k b (Finset.mem_range.mp hb)
    _ = ((s.extractors k).length : ℝ) * h.ceiling i := by simp
    _ ≤ _ := h.large _ _ _ hne ha

def table [Fintype A] (h : s.Measured μ) (i a : A) : GoLeftReserve.ValueTable J A where
  families := Finset.univ
  last k := (s.extractors k).length
  observerRank k := s.rank k i
  comparatorRank k := s.rank k a
  strips j k n := (μ i).real (stripPrefix (s.strip j k) n)
  bonus j k := (μ i).real (s.base j i) - (μ i).real (s.base j k)
  mono j k _ _ le := measureReal_mono (prefix_mono (s.strip j k) le)
  initially j k := by simpa [stripPrefix] using sub_nonneg.mpr (h.own_best i j k)
  paid_at_own_mark j k n hn le :=
    (s.own_prefix h i j k (le.trans hn)).symm.le.trans (measureReal_mono (prefix_mono _ le))
  below_own_mark j k n hn le := by
    by_cases ha : s.rank k i ≤ (s.extractors k).length
    · exact (measureReal_mono (μ := μ i) (prefix_mono _ le)).trans (s.own_prefix h i j k ha).le
    · have ne : i ≠ k := by rintro rfl; simp [rank] at ha
      have hem : i ∉ s.extractors k := by
        intro hm
        have := List.idxOf_lt_length_iff.mpr hm
        simp [rank, ne] at ha
        omega
      exact (measureReal_mono (μ := μ i) (prefix_mono _ hn)).trans (s.no_mark h i j k ne hem)

/-- After an exchange the holder's own physical value is its original
value in the snapshot. This includes a fully offered label and plateaus. -/
theorem neutral_exchange (h : s.Measured μ) (i : A) (j : J) (k : A)
    (canTake : s.rank k i ≤ (s.extractors k).length) :
    (μ i).real (s.held j k (s.rank k i)) = (μ i).real (s.base j i) := by
  rw [s.held_value, s.own_prefix h i j k canTake]
  ring

/-- Frozen gain used in TableMove.observed is an equality derived from
physical sets, measured prefix marks and the actual allocation of labels. -/
theorem frozen_gain [Fintype A] (h : s.Measured μ) (i a : A) (j : J) (label : A ≃ A)
    (canTake : s.rank (label i) i ≤ (s.extractors (label i)).length) :
    (μ i).real (s.held j (label i) (s.rank (label i) i)) -
        (μ i).real (s.held j (label a) (s.rank (label a) a)) =
      (s.table h i a).bonus j (label a) -
        (s.table h i a).strips j (label a) (s.rank (label a) a) := by
  rw [s.neutral_exchange h i j (label i) canTake, s.held_value]
  change _ = ((μ i).real (s.base j i) - (μ i).real (s.base j (label a))) - (μ i).real (stripPrefix (s.strip j (label a)) (s.rank (label a) a))
  ring

end Snapshots
end AzizMackenzie.GoLeftPhysical

