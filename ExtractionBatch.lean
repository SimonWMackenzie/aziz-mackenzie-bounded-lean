import ExtractionTables
namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut Set

theorem bound_nonneg (xs : List IntervalLists.Interval) : 0 ≤ bound xs := by
  induction xs with
  | nil => exact le_rfl
  | cons _ _ ih => exact ih.trans (le_max_right _ _)

/-- The query continuation can inspect the actual reply as well as its values. -/
theorem collect_replies {n budget : ℕ} (p : Profile n) (xs : Table n)
    (valid : TableValid (profileVal p) xs) (b : Fin n → ℝ)
    (is : List (Fin n)) (legal : ∀ i ∈ is, 0 ≤ b i ∧ b i ≤ amount i xs)
    (next : List (Mark n) → Program n budget)
    (finish : ∀ ms, ms.map Mark.agent = is →
      (∀ m ∈ ms, ∃ r, Certified (profileVal p) m.agent xs (b m.agent) r ∧
        m = capture m.agent r) → Verified p (next ms)) :
    Verified p (collect xs b is next) := by
  induction is generalizing next with
  | nil => exact finish [] rfl (by simp)
  | cons i is ih =>
    have hi := legal i List.mem_cons_self
    apply CompileTrim.split_ok p i xs _ valid hi.1 hi.2
    intro r hr
    apply ih (fun j hj => legal j (List.mem_cons_of_mem _ hj))
    intro ms hm rec
    apply finish
    · simp [capture,hm]
    · intro m member
      rcases List.mem_cons.mp member with rfl|member
      · exact ⟨r,hr,rfl⟩
      · exact rec m member

/-- Mark all insignificant bonuses on one snapshot label. Ties are resolved by
agent number. Carve the resulting strips and return the remaining physical cells. -/
noncomputable def batch {n budget : ℕ} (xs : Table n) (b : Fin n → ℝ) (is : List (Fin n))
    (next : List (Bundle n) → Table n → Program n budget) : Program n (cost n budget is) :=
  collect xs b is fun ms =>
    let t := carve (fun j => amount j xs) xs (sortMarks ms)
    next t.1 t.2

theorem batch_ok {n budget : ℕ} (p : Profile n) (xs : Table n)
    (valid : TableValid (profileVal p) xs) (order : IntervalLists.Ordered (xs.map Cell.ends))
    (b : Fin n → ℝ) (is : List (Fin n)) (legal : ∀ i ∈ is, 0 ≤ b i ∧ b i ≤ amount i xs)
    (next : List (Bundle n) → Table n → Program n budget)
    (finish : ∀ marks bundles tail,
      (marks.map Mark.agent).Perm is →
      marks.Pairwise (fun a b => a.endpoint ≤ b.endpoint) →
      (∀ m ∈ marks, 0 ≤ m.endpoint) →
      (∀ m ∈ marks, Exact p xs b m) →
      Carved p (area xs) 0 marks bundles tail → Verified p (next bundles tail)) :
    Verified p (batch xs b is next) := by
  apply collect_replies p xs valid b is legal
  intro ms hm replies
  let sorted := sortMarks ms
  have perm : sorted.Perm ms := List.mergeSort_perm _ _
  have replyFor (m : Mark n) (h : m ∈ sorted) :
      ∃ r, Certified (profileVal p) m.agent xs (b m.agent) r ∧ m = capture m.agent r :=
    replies m (perm.mem_iff.mp h)
  have report (m) (h : m ∈ sorted) : Exact p xs b m := by
    obtain ⟨r,hr,eq⟩ := replyFor m h
    have hx := capture_exact p xs order b m.agent r hr
    rwa [←eq] at hx
  have increasing := sorted_marks ms
  have starts (m : Mark n) (h : m ∈ sorted) : 0 ≤ m.endpoint := by
    obtain ⟨r,_,eq⟩ := replyFor m h
    exact (bound_nonneg _).trans_eq (congrArg Mark.endpoint eq).symm
  apply finish sorted _ _ (by simpa only [hm] using perm.map Mark.agent) increasing starts report
  apply carve_ok p (area xs) (area_meas xs) (fun j => amount j xs)
    (fun j => value_area p j xs valid order) sorted 0 xs valid order
  · exact (Set.inter_eq_left.mpr (area_pos valid)).symm
  · exact starts
  · exact increasing
  · intro m h j
    exact (report m h).2.1 j

theorem mark_cost (n budget : ℕ) (is : List (Fin n)) :
    cost n budget is = budget + is.length*(n+1) := by
  induction is with
  | nil => simp [cost]
  | cons i is ih => simp [cost,ih,Nat.add_mul,Nat.add_assoc]

end AzizMackenzie.ExtractionMarks

