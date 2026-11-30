import CompileTrim

/-! A genuine query tree for the strict part of a symbolic mark on a
possibly disconnected, measured label. A common physical endpoint and
the suffix values of every observer are returned from the same split. -/
namespace AzizMackenzie.SuffixCut
open Target MeasureTheory Set

abbrev Table (n : ℕ) := List (Physical.Cell n)
def support {n : ℕ} (xs : Table n) := IntervalLists.carrier (xs.map Physical.Cell.ends)
noncomputable def suffix {n : ℕ} (p : Profile n) (j : Fin n) (xs : Table n) (x : ℝ) :=
  (p.μ j).real (support xs ∩ Ici x)
def position {n : ℕ} (xs : Table n) : ℝ :=
  match xs with
  | [] => 0
  | c :: _ => c.ends.1

theorem suffix_antitone {n : ℕ} (p : Profile n) (i : Fin n) (xs : Table n) :
    Antitone (suffix p i xs) := by
  letI := p.finite i
  exact fun _ _ h => measureReal_mono
    (Set.inter_subset_inter (by rfl) (Set.Ici_subset_Ici.mpr h))

private theorem right_support {n : ℕ} {v : Fin n → Physical.Valuation} {i : Fin n}
    {xs : Table n} {t : ℝ} {r : Physical.Result n} (h : Physical.Certified v i xs t r)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends)) (ne : r.right ≠ []) :
    support r.right = support xs ∩ Ici (position r.right) := by
  cases hr : r.right with
  | nil => contradiction
  | cons c cs =>
    have hv := h.rightValid c (by simp [hr])
    have sorted := List.pairwise_append.mp (h.partition.ordered ord)
    have others : ∀ d ∈ cs.map Physical.Cell.ends, c.ends.2 ≤ d.1 :=
      (List.pairwise_cons.mp (by simpa [hr] using sorted.2.1 :
        (c.ends::cs.map Physical.Cell.ends).Pairwise (fun a b => a.2 ≤ b.1))).1
    have first : c.ends ∈ r.right.map Physical.Cell.ends := by simp [hr]
    have eqcover : support xs = support r.left ∪ support r.right := h.partition.carrier_eq
    have pos : position r.right = c.ends.1 := by simp [hr,position]
    rw [←hr]
    ext y
    constructor
    · intro hy
      refine ⟨?_,?_⟩
      · rw [eqcover]; exact Or.inr hy
      · obtain ⟨d,hd,hy⟩ := IntervalLists.mem_carrier.mp hy
        rw [pos]
        change c.ends.1 ≤ y
        simp only [hr,List.map_cons,List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hy.1
        · exact hv.order.trans ((others d hd).trans hy.1)
    · rintro ⟨hy,lb⟩
      rw [eqcover] at hy
      rcases hy with hl | hrmem
      · obtain ⟨d,hd,hy⟩ := IntervalLists.mem_carrier.mp hl
        have max := (h.partition.separates ord d hd c.ends first)
        change position r.right ≤ y at lb
        rw [pos] at lb
        have he : y = c.ends.1 := le_antisymm (hy.2.trans max) lb
        apply IntervalLists.mem_carrier.mpr
        subst y
        exact ⟨c.ends,first,le_rfl,hv.order⟩
      · exact hrmem

/-- A call uses at most n+1 additional queries. The table is independent
of the valuation profile and the next computation sees only replies. -/
noncomputable def run {n budget : ℕ} (i : Fin n) (xs : Table n) (t : ℝ)
    (next : ℝ → (Fin n → ℝ) → Program n budget) : Program n (budget+(n+1)) :=
  CompileTrim.split i xs (Physical.amount i xs - t) (fun r =>
    next (position r.right) (fun j => Physical.amount j r.right))

theorem run_ok {n budget : ℕ} (p : Profile n) (i : Fin n) (xs : Table n)
    (valid : Physical.TableValid (PhysicalTarget.profileVal p) xs)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends))
    (a z t : ℝ) (lo : suffix p i xs z < t) (hi : t < suffix p i xs a)
    (next : ℝ → (Fin n → ℝ) → Program n budget)
    (post : ∀ x vals, a < x → x < z → vals i = t →
      (∀ j, vals j = suffix p j xs x) → Verified p (next x vals)) :
    Verified p (run i xs t next) := by
  have pos := lt_of_le_of_lt (measureReal_nonneg : 0 ≤ suffix p i xs z) lo
  have upper : suffix p i xs a ≤ Physical.amount i xs := by
    letI := p.finite i
    rw [PhysicalTarget.cached_union_value p i xs valid ord]
    exact measureReal_mono Set.inter_subset_left
  apply CompileTrim.trim_ok p i xs t valid pos.le (hi.le.trans upper)
  intro r h mass
  have ne : r.right ≠ [] := by
    intro he; change Physical.amount i r.right = t at mass
    rw [he] at mass
    exact pos.ne' mass.symm
  have phys (j : Fin n) : Physical.amount j r.right = suffix p j xs (position r.right) := by
    have sorted := List.pairwise_append.mp (h.partition.ordered ord)
    rw [PhysicalTarget.cached_union_value p j r.right h.rightValid sorted.2.1]
    exact congrArg (p.μ j).real (right_support h ord ne)
  have eqp := (phys i).symm.trans mass
  apply post _ _ _ _ mass phys
  · by_contra! hle
    have hh := suffix_antitone p i xs hle
    linarith
  · by_contra! hle
    have hh := suffix_antitone p i xs hle
    linarith

end AzizMackenzie.SuffixCut
