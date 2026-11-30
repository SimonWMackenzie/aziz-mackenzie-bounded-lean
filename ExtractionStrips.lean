import ExtractionMarks
import Mathlib.Data.List.Sort
namespace AzizMackenzie.ExtractionMarks
open Set MeasureTheory

/-- The fixed agent order resolves physical ties independently of valuation reports. -/
noncomputable def before (a b : Mark n) : Bool :=
  decide (a.endpoint < b.endpoint ∨ (a.endpoint = b.endpoint ∧ a.agent ≤ b.agent))

private theorem before_trans (a b c : Mark n) :
    before a b → before b c → before a c := by
  simp only [before, decide_eq_true_eq]
  rintro (hab|⟨eab,hab⟩) (hbc|⟨ebc,hbc⟩)
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (hab.trans_eq ebc)
  · exact Or.inl (eab.trans_lt hbc)
  · exact Or.inr ⟨eab.trans ebc,hab.trans hbc⟩

private theorem before_total (a b : Mark n) : before a b || before b a := by
  simp only [Bool.or_eq_true, before, decide_eq_true_eq]
  rcases lt_trichotomy a.endpoint b.endpoint with h|h|h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.agent b.agent with le|le
    · exact Or.inl (Or.inr ⟨h,le⟩)
    · exact Or.inr (Or.inr ⟨h.symm,le⟩)
  · exact Or.inr (Or.inl h)

noncomputable def sortMarks (ms : List (Mark n)) := ms.mergeSort before

theorem sorted_marks (ms : List (Mark n)) :
    (sortMarks ms).Pairwise (fun a b => a.endpoint ≤ b.endpoint) := by
  have sorted := List.pairwise_mergeSort before_trans before_total ms
  apply sorted.imp
  intro a b h
  rcases (of_decide_eq_true h) with lt|⟨eq,_⟩
  · exact lt.le
  · exact eq.le

/-- Geometry and numeric cache of one strip, indexed by its right-hand mark. -/
structure Strip (n : ℕ) where
  marker : Mark n
  low : ℝ
  cached : Fin n → ℝ

def strips (lo : ℝ) (paid : Fin n → ℝ) : List (Mark n) → List (Strip n)
  | [] => []
  | m::ms => ⟨m,lo,fun j => m.values j - paid j⟩ :: strips m.endpoint m.values ms

def Strip.piece (R : Set ℝ) (s : Strip n) : Set ℝ :=
  R ∩ Ioc s.low s.marker.endpoint

theorem strip_deposit (R : Set ℝ) {a b : ℝ} (h : a ≤ b) :
    Disjoint (R ∩ Iic a) (R ∩ Ioc a b) ∧ (R ∩ Iic a) ∪ (R ∩ Ioc a b) = R ∩ Iic b := by
  refine ⟨disjoint_left.mpr (fun x ha hb => (not_lt_of_ge ha.2) hb.2.1),?_⟩
  ext x
  constructor
  · rintro (⟨hr,ha⟩|⟨hr,_,hb⟩)
    · exact ⟨hr,ha.trans h⟩
    · exact ⟨hr,hb⟩
  · rintro ⟨hr,hb⟩
    rcases le_or_gt x a with ha|ha
    · exact Or.inl ⟨hr,ha⟩
    · exact Or.inr ⟨hr,ha,hb⟩

theorem strip_cache (R : Set ℝ) (meas : MeasurableSet R) (μ : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (lo : ℝ) (paid : Fin n → ℝ)
    (ms : List (Mark n)) (order : ms.Pairwise (fun a b => a.endpoint ≤ b.endpoint))
    (starts : ∀ m ∈ ms, lo ≤ m.endpoint)
    (old : ∀ j, paid j = (μ j).real (R ∩ Iic lo))
    (current : ∀ m ∈ ms, ∀ j, m.values j = (μ j).real (R ∩ Iic m.endpoint)) :
    ∀ s ∈ strips lo paid ms, ∀ j, s.cached j = (μ j).real (s.piece R) := by
  induction ms generalizing lo paid with
  | nil => simp [strips]
  | cons m ms ih =>
    intro s hs j
    rcases List.mem_cons.mp hs with rfl|hs
    · obtain ⟨hd, eq⟩ := strip_deposit R (starts m (by simp))
      have sum := measureReal_union (μ := μ j) hd (meas.inter measurableSet_Ioc)
      rw [eq] at sum
      change m.values j - paid j = _
      rw [current m (by simp),old]
      exact sub_eq_of_eq_add (sum.trans (add_comm _ _))
    · obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
      exact ih m.endpoint m.values rest first (current m (by simp))
        (fun k hk => current k (List.mem_cons_of_mem _ hk)) s hs j

theorem coincident_empty {R : Set ℝ} {s : Strip n} (tie : s.low = s.marker.endpoint) :
    s.piece R = ∅ := by simp [Strip.piece,tie]

end AzizMackenzie.ExtractionMarks
