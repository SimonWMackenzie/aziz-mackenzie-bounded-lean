import RootRecords
import SuffixCut

/-! Use the elementary-interval tables produced by the cutter to initial
all whole/empty symbolic comparisons, without further valuation queries.
Each label uses its own physical hull, including labels made up of several
separate components. A label with no physical cake has hull [0,0]. -/
namespace AzizMackenzie.RootMeasured

open Records Target MeasureTheory Set

variable {n m : ℕ}

abbrev Table (n : ℕ) := List (Physical.Cell n)

noncomputable def left : Table n → ℝ
  | [] => 0
  | c :: cs => (cs.map (fun a => a.ends.1)).foldr min c.ends.1

noncomputable def right : Table n → ℝ
  | [] => 0
  | c :: cs => (cs.map (fun a => a.ends.2)).foldr max c.ends.2

private theorem fold_lower (xs : List ℝ) (a : ℝ) :
    xs.foldr min a ≤ a ∧ ∀ x ∈ xs, xs.foldr min a ≤ x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    constructor
    · exact (min_le_right _ _).trans ih.1
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2 y hy)

private theorem fold_upper (xs : List ℝ) (a : ℝ) :
    a ≤ xs.foldr max a ∧ ∀ x ∈ xs, x ≤ xs.foldr max a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    constructor
    · exact ih.1.trans (le_max_right _ _)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_max_left _ _
      · exact (ih.2 y hy).trans (le_max_right _ _)

theorem endpoints_in_hull (xs : Table n) (c : Physical.Cell n) (hc : c ∈ xs) :
    left xs ≤ c.ends.1 ∧ c.ends.2 ≤ right xs := by
  cases xs with
  | nil => simp at hc
  | cons y ys =>
    rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨(fold_lower _ _).1,(fold_upper _ _).1⟩
    · exact ⟨(fold_lower _ _).2 _ (List.mem_map.mpr ⟨c,h,rfl⟩),
          (fold_upper _ _).2 _ (List.mem_map.mpr ⟨c,h,rfl⟩)⟩

theorem support_in_hull (xs : Table n) {x : ℝ} (hx : x ∈ SuffixCut.support xs) :
    left xs ≤ x ∧ x ≤ right xs := by
  obtain ⟨l,hl,hm⟩ := IntervalLists.mem_carrier.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hl
  have b := endpoints_in_hull xs c hc
  exact ⟨b.1.trans hm.1,hm.2.trans b.2⟩

theorem whole_score (v : Profile n) (i : Fin n) (xs : Table n)
    (valid : Physical.TableValid (PhysicalTarget.profileVal v) xs)
    (sorted : IntervalLists.Ordered (xs.map Physical.Cell.ends)) :
    Physical.amount i xs = SuffixCut.suffix v i xs (left xs) := by
  have h : SuffixCut.support xs ∩ Ici (left xs) = SuffixCut.support xs :=
    Set.inter_eq_left.mpr fun x hx => (support_in_hull xs hx).1
  rw [SuffixCut.suffix,h]
  exact PhysicalTarget.cached_union_value _ _ _ valid sorted

theorem empty_score (v : Profile n) (i : Fin n) (xs : Table n) :
    SuffixCut.suffix v i xs (right xs) = 0 := by
  letI := v.finite i
  letI := v.atomless i
  have incl : SuffixCut.support xs ∩ Ici (right xs) ⊆ {right xs} := by
    intro x hx
    exact Set.mem_singleton_iff.mpr (le_antisymm (support_in_hull xs hx.1).2 hx.2)
  apply le_antisymm _ measureReal_nonneg
  exact (measureReal_mono incl).trans (by simp [measureReal_def])

/-- This initialization reads only the supplied table. It adds no query to
the program that cut the labels and recorded their elementary masses. -/
noncomputable def initial (tables : Fin m → Table n) : State (Fin n) (Fin m) 0 :=
  fromCache (fun k => left (tables k)) (fun k => right (tables k))
    (fun k i => Physical.amount i (tables k))

theorem initialize_valid (v : Profile n) (tables : Fin m → Table n)
    (valid : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (sorted : ∀ k, IntervalLists.Ordered ((tables k).map Physical.Cell.ends)) :
    Valid (initial tables) (fun k i x => SuffixCut.suffix v i (tables k) x) ∧
      Separate (initial tables) := by
  refine ⟨fromCache_valid _ _ _ _ (fun k i => whole_score v i _ (valid k) (sorted k))
    ?_ ?_ (fun k i => empty_score v i _),
    root_separate (fun k => left (tables k)) (fun k => right (tables k))
      (fun k (i : Fin n) _ => Physical.amount i (tables k))⟩
  · intro k
    cases he : tables k with
    | nil => exact le_rfl
    | cons c cs =>
      have mem : c ∈ tables k := by simp [he]
      have bv := endpoints_in_hull (tables k) c mem
      simpa only [←he] using bv.1.trans ((valid k c mem).order.trans bv.2)
  · intro k i
    rw [whole_score v i _ (valid k) (sorted k)]
    exact measureReal_nonneg

end AzizMackenzie.RootMeasured
