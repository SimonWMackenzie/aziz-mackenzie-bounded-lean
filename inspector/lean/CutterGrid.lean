import Target

/-! The cutter's equal-division step on a connected interval, as actual
Robertson--Webb queries. The continuation receives the internal endpoints
in physical order. Zero total is handled by geometric subdivision. -/

namespace AzizMackenzie.CutterGrid
open Set MeasureTheory Target

/-- Increase the available height without issuing a query. -/
def pad {n : ℕ} : {k : ℕ} → Program n k → Program n (k+1)
  | _, .done p => .done p
  | _, .eval i a b next => .eval i a b fun x => pad (next x)
  | _, .cut i a t next => .cut i a t fun x => pad (next x)

theorem pad_ok {n k : ℕ} (v : Profile n) (p : Program n k) :
    Verified v p → Verified v (pad p) := by
  induction p with
  | done out => exact id
  | eval i a b next ih => exact fun h => ⟨h.1, ih _ h.2⟩
  | cut i a t next ih => exact fun h => ⟨h.1, fun x hx => ih _ (h.2 x hx)⟩

/-- The leftmost of k+2 equal-length parts. A total program must also
specify behavior on histories inconsistent with the input assumptions. -/
noncomputable def geometric (k : ℕ) (a b : Point) : Point := by
  let x := a.val + (b.val-a.val)/((k:ℝ)+2)
  by_cases h : a ≤ b
  · have hden : (1:ℝ) ≤ (k:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hab : a.val ≤ b.val := h
    have hlo : 0 ≤ (b.val-a.val)/((k:ℝ)+2) := by positivity
    have hhi := div_le_self (sub_nonneg.mpr hab) hden
    exact ⟨x, by dsimp [x]; constructor <;> linarith [a.property.1,b.property.2]⟩
  · exact a

theorem geometric_between (k : ℕ) (a b : Point) (h : a ≤ b) :
    a ≤ geometric k a b ∧ geometric k a b ≤ b := by
  have hab : a.val ≤ b.val := h
  have hden : (1:ℝ) ≤ (k:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlo : 0 ≤ (b.val-a.val)/((k:ℝ)+2) := by positivity
  have hhi := div_le_self (sub_nonneg.mpr hab) hden
  simp only [geometric, dif_pos h]
  change a.val ≤ a.val + _ ∧ a.val + _ ≤ b.val
  constructor <;> linarith

/-- Endpoints of exactly consecutive portions, each of mass t. -/
inductive EqualGrid (μ : Measure ℝ) (t : ℝ) : Point → Point → List Point → Prop
  | last (a b) (order : a ≤ b) (mass : value μ a b = t) : EqualGrid μ t a b []
  | step {a x b rest} (order : a ≤ x) (mass : value μ a x = t)
      (tail : EqualGrid μ t x b rest) : EqualGrid μ t a b (x::rest)

private theorem add_interval {n : ℕ} (v : Profile n) (i : Fin n)
    {a x b : Point} (ax : a ≤ x) (xb : x ≤ b) :
    value (v.μ i) a x + value (v.μ i) x b = value (v.μ i) a b := by
  letI := v.finite i
  letI := v.atomless i
  have hd : Disjoint (Icc a.val x.val) (Ioc x.val b.val) :=
    disjoint_left.mpr fun _ hl hr => (not_lt_of_ge hl.2) hr.1
  have eqend : (v.μ i).real (Ioc x.val b.val) = (v.μ i).real (Icc x.val b.val) :=
    measureReal_congr Ioc_ae_eq_Icc
  have h := measureReal_union (μ := v.μ i) hd measurableSet_Ioc
  rw [Icc_union_Ioc_eq_Icc (show a.val ≤ x.val from ax) (show x.val ≤ b.val from xb), eqend] at h
  exact h.symm

/-- Perform the k internal cuts for k+1 equal parts. Positive targets
are queried, and a zero target is handled without a cut reply. -/
noncomputable def draw {n budget : ℕ} (i : Fin n) (t : ℝ) :
    (k : ℕ) → Point → Point → (List Point → Program n budget) → Program n (budget+k)
  | 0, _, _, next => next []
  | k+1, a, b, next =>
      let tail (x : Point) := draw i t k x b (fun xs => next (x::xs))
      if t = 0 then pad (tail (geometric k a b)) else .cut i a t tail

theorem draw_ok {n budget : ℕ} (v : Profile n) (i : Fin n) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) (a b : Point) (ab : a ≤ b)
    (total : value (v.μ i) a b = ((k:ℝ)+1)*t)
    (next : List Point → Program n budget)
    (kn : ∀ xs, xs.length = k → EqualGrid (v.μ i) t a b xs → Verified v (next xs)) :
    Verified v (draw i t k a b next) := by
  induction k generalizing a next with
  | zero =>
    apply kn [] rfl
    exact .last a b ab (by simpa using total)
  | succ k ih =>
    have tot : value (v.μ i) a b = ((k:ℝ)+2)*t := by
      rw [total]; push_cast; ring
    have step (x : Point) (ax : a ≤ x) (xb : x ≤ b) (eqx : value (v.μ i) a x = t) :
        Verified v (draw i t k x b (fun xs => next (x::xs))) := by
      have add := add_interval v i ax xb
      apply ih x xb (by rw [eqx, tot] at add; linarith) (fun xs => next (x::xs))
      intro xs len cert
      exact kn (x::xs) (by simp [len]) (.step ax eqx cert)
    by_cases hz : t = 0
    · simp only [draw, hz, if_true]
      apply pad_ok
      obtain ⟨ax,xb⟩ := geometric_between k a b ab
      have zero : value (v.μ i) a b = 0 := by rw [tot,hz,mul_zero]
      have xzero : value (v.μ i) a (geometric k a b) = 0 := by
        letI := v.finite i
        refine le_antisymm ?_ measureReal_nonneg
        calc
          value (v.μ i) a (geometric k a b) ≤ value (v.μ i) a b :=
            measureReal_mono (Icc_subset_Icc_right xb)
          _ = 0 := zero
      simpa [hz] using step (geometric k a b) ax xb (xzero.trans hz.symm)
    · simp only [draw, hz, if_false]
      have pos : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
      have fit : t < value (v.μ i) a b := by
        rw [tot]
        nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) ht]
      obtain ⟨x, _, hx⟩ := v.divisible i a b ab t ht fit.le
      refine ⟨⟨x,hx⟩, ?_⟩
      intro y hy
      have yb : y ≤ b := by
        by_contra! h
        letI := v.finite i
        have m : value (v.μ i) a b ≤ value (v.μ i) a y :=
          measureReal_mono (Icc_subset_Icc_right h.le)
        linarith [hy.2]
      exact step y hy.1 yb hy.2

/-- One Eval followed by at most k Cuts. Neither the tree nor its
continuation has access to the input valuation profile. -/
noncomputable def equalParts {n budget : ℕ} (i : Fin n) (k : ℕ)
    (a b : Point) (next : List Point → Program n budget) : Program n (budget+k+1) :=
  .eval i a b fun m => draw i (m/((k:ℝ)+1)) k a b next

theorem equalParts_ok {n budget : ℕ} (v : Profile n) (i : Fin n) (k : ℕ)
    (a b : Point) (hab : a ≤ b) (next : List Point → Program n budget)
    (kn : ∀ xs, xs.length = k → EqualGrid (v.μ i) (value (v.μ i) a b / ((k:ℝ)+1)) a b xs →
      Verified v (next xs)) : Verified v (equalParts i k a b next) := by
  refine ⟨hab, ?_⟩
  apply draw_ok v i _ (div_nonneg measureReal_nonneg (by positivity)) k a b hab _ _ kn
  field_simp
  rfl

/-- Open-left physical pieces assign each internal endpoint only once.
The initial left endpoint can be attached to the first piece. -/
def parts : Point → Point → List Point → List (Set ℝ)
  | a, b, [] => [Ioc a.val b.val]
  | a, b, x :: xs => Ioc a.val x.val :: parts x b xs

theorem EqualGrid.ordered {μ : Measure ℝ} {t : ℝ} {a b : Point} {xs : List Point}
    (grid : EqualGrid μ t a b xs) : a ≤ b := by
  induction grid with
  | last _ _ h _ => exact h
  | step h _ _ ih => exact h.trans ih

theorem physical_parts {n : ℕ} (v : Profile n) (i : Fin n) {t : ℝ}
    {a b : Point} {xs : List Point} (grid : EqualGrid (v.μ i) t a b xs) :
    (⋃ p ∈ parts a b xs, p) = Ioc a.val b.val ∧
    (parts a b xs).Pairwise Disjoint ∧
    ∀ p ∈ parts a b xs, (v.μ i).real p = t := by
  letI := v.atomless i
  induction grid with
  | last a b hab hv =>
    refine ⟨by simp [parts], by simp [parts], ?_⟩
    intro p hp
    simp only [parts, List.mem_singleton] at hp
    subst p
    exact (measureReal_congr Ioc_ae_eq_Icc).trans hv
  | @step a x b rest ax hv tail ih =>
    obtain ⟨hu,hd,hm⟩ := ih
    have prefixMass : (v.μ i).real (Ioc a.val x.val) = t :=
      (measureReal_congr Ioc_ae_eq_Icc).trans hv
    have incl : ∀ p ∈ parts x b rest, p ⊆ Ioc x.val b.val := by
      intro p hp y hy
      rw [← hu]
      exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,hy⟩⟩
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,hd⟩, ?_⟩
    · ext y
      constructor
      · intro hy
        obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hy
        obtain ⟨hm,hy⟩ := Set.mem_iUnion.mp hp
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hy.1, hy.2.trans tail.ordered⟩
        · have hh := incl _ hm hy
          exact ⟨lt_of_le_of_lt ax hh.1,hh.2⟩
      · intro hy
        rcases le_or_gt y x.val with h|h
        · exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
            ⟨List.mem_cons_self, (show y ∈ Ioc a.val x.val from ⟨hy.1,h⟩)⟩⟩
        · have mem : y ∈ Ioc x.val b.val := ⟨h,hy.2⟩
          rw [← hu] at mem
          obtain ⟨p,hp⟩ := Set.mem_iUnion.mp mem
          obtain ⟨hm,hy⟩ := Set.mem_iUnion.mp hp
          exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr
            ⟨List.mem_cons_of_mem _ hm,hy⟩⟩
    · intro p hp
      exact Set.disjoint_left.mpr fun _ hy hy' =>
        (not_lt_of_ge hy.2) ((incl p hp) hy').1
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact prefixMass
      · exact hm p hp

end AzizMackenzie.CutterGrid
