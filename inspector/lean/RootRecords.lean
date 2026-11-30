import InsertRecord

/-! Initialization of the concrete suffix chains. Each root label has two
different records, even when its available physical interval has zero length.
Their stable IDs also distinguish the pieces on which coincident endpoints
occur. -/
namespace AzizMackenzie.Records

variable {A K : Type} {m d : ℕ}

private def rootLookup {B : Type} (whole empty : Fin m → B) (fallback : B) (r : ℕ) : B :=
  if h : r / 2 < m then
    if r % 2 = 0 then whole ⟨r / 2, h⟩ else empty ⟨r / 2, h⟩
  else fallback

@[simp] private theorem lookup_even {B : Type} (f g : Fin m → B) (b : B) (k : Fin m) :
    rootLookup f g b (2*k.val) = f k := by
  have hd : (2*k.val)/2 = k.val := by omega
  have hm : (2*k.val)%2 = 0 := by omega
  simp [rootLookup, hd, hm, k.isLt]

@[simp] private theorem lookup_odd {B : Type} (f g : Fin m → B) (b : B) (k : Fin m) :
    rootLookup f g b (2*k.val+1) = g k := by
  have hd : (2*k.val+1)/2 = k.val := by omega
  have hm : (2*k.val+1)%2 = 1 := by omega
  simp [rootLookup, hd, hm, k.isLt]

/-- There is no restriction on the geometric order of distinct root labels.
Intervals are ordered separately on each input piece. -/
def root (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ) : State A (Fin m) 0 where
  next := 2*m
  chain k := [2*k.val, 2*k.val+1]
  endpoint := rootLookup start stop 0
  score a := rootLookup (fun k => toLex (phys k a (start k), (1 : ℚ)))
    (fun _ => toLex ((0 : ℝ), (0 : ℚ))) (toLex ((0 : ℝ), (0 : ℚ)))

@[simp] theorem root_whole_score (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ)
    (a : A) (k : Fin m) : (root start stop phys).score a (2*k.val) =
      toLex (phys k a (start k), (1 : ℚ)) := by simp [root]; rfl

@[simp] theorem root_empty_score (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ)
    (a : A) (k : Fin m) : (root start stop phys).score a (2*k.val+1) =
      toLex ((0 : ℝ), (0 : ℚ)) := by simp [root]; rfl

@[simp] theorem root_whole_endpoint (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ)
    (k : Fin m) : (root start stop phys).endpoint (2*k.val) = start k := by simp [root]

@[simp] theorem root_empty_endpoint (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ)
    (k : Fin m) : (root start stop phys).endpoint (2*k.val+1) = stop k := by simp [root]

@[simp] theorem root_chain (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ)
    (k : Fin m) : (root start stop phys).chain k = [2*k.val, 2*k.val+1] := rfl

theorem root_valid_of_endpoints (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ)
    (hpos : ∀ k, start k ≤ stop k)
    (hvals : ∀ k i, phys k i (stop k) ≤ phys k i (start k))
    (empty : ∀ k i, phys k i (stop k) = 0) : Valid (root start stop phys) phys := by
  constructor
  · intro k
    have hb : (root start stop phys).Before (2*k.val) (2*k.val+1) := by
      constructor
      · simpa [root] using hpos k
      · intro a
        simp only [root, lookup_even, lookup_odd]
        have h := hvals k a
        rw [empty] at h
        apply Prod.Lex.toLex_lt_toLex.mpr
        rcases h.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, by change (0 : ℚ) < 1; norm_num⟩
    change ([2*k.val,2*k.val+1] : List ℕ).Pairwise _
    exact List.Pairwise.cons (by simpa using hb) (by simp)
  · intro k r hr
    change r ∈ [2*k.val,2*k.val+1] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    change r < 2*m
    have hk := k.isLt
    omega
  · intro k r hr a
    change r ∈ [2*k.val,2*k.val+1] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [root]
    · simp [root, empty]

/-- An antitone physical suffix valuation supplies the endpoint inequality. -/
theorem root_valid (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ)
    (hpos : ∀ k, start k ≤ stop k) (anti : ∀ k i, Antitone (phys k i))
    (empty : ∀ k i, phys k i (stop k) = 0) : Valid (root start stop phys) phys :=
  root_valid_of_endpoints _ _ _ hpos (fun k i => anti k i (hpos k)) empty

/-- For a physical query program the initial scores are read from the
recorded whole-piece valuation table. No valuation function is an input. -/
def fromCache (start stop : Fin m → ℝ) (whole : Fin m → A → ℝ) : State A (Fin m) 0 :=
  root start stop (fun k i _ => whole k i)

theorem fromCache_eq_root (start stop : Fin m → ℝ) (whole : Fin m → A → ℝ)
    (phys : Fin m → A → ℝ → ℝ) (cache : ∀ k i, whole k i = phys k i (start k)) :
    fromCache start stop whole = root start stop phys := by
  have hfun : whole = fun k i => phys k i (start k) := funext fun k => funext (cache k)
  rw [hfun]
  rfl

theorem fromCache_valid (start stop : Fin m → ℝ) (whole : Fin m → A → ℝ)
    (phys : Fin m → A → ℝ → ℝ) (cache : ∀ k i, whole k i = phys k i (start k))
    (hpos : ∀ k, start k ≤ stop k) (nonneg : ∀ k i, 0 ≤ whole k i)
    (empty : ∀ k i, phys k i (stop k) = 0) : Valid (fromCache start stop whole) phys := by
  rw [fromCache_eq_root _ _ _ _ cache]
  apply root_valid_of_endpoints _ _ _ hpos _ empty
  intro k i
  rw [empty, ←cache]
  exact nonneg k i

/-- Record membership determines its root label. -/
def Separate (s : State A K d) : Prop :=
  ∀ ⦃k k' : K⦄ ⦃r : ℕ⦄, r ∈ s.chain k → r ∈ s.chain k' → k = k'

theorem root_separate (start stop : Fin m → ℝ) (phys : Fin m → A → ℝ → ℝ) :
    Separate (root start stop phys) := by
  intro k k' r hr hr'
  change r ∈ [2*k.val, 2*k.val+1] at hr
  change r ∈ [2*k'.val, 2*k'.val+1] at hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hr'
  apply Fin.ext
  omega

theorem Separate.refine {s : State A K d} (hs : Separate s) (bonus : A → ℕ → ℚ) :
    Separate (s.refine bonus) := hs

theorem Separate.insert [DecidableEq K] {s : State A K d} {phys : K → A → ℝ → ℝ}
    (unique : Separate s) (valid : Valid s phys)
    {k : K} {pre post : List ℕ} {u l : ℕ} (hs : s.chain k = pre ++ u :: l :: post)
    (x : ℝ) (Q : A → Value d) :
    Separate (Records.insert s k pre u l post x Q) := by
  let t := Records.insert s k pre u l post x Q
  have origin {j : K} {r : ℕ} (hr : r ∈ t.chain j) :
      r ∈ s.chain j ∨ (r = s.next ∧ j = k) := by
    by_cases hj : j = k
    · subst j
      rcases (mem_inserted hs).1 hr with he | hm
      · exact .inr ⟨he,rfl⟩
      · exact .inl hm
    · exact .inl (by simpa only [t, insert_chain_else hj] using hr)
  intro i j r hi hj
  rcases origin hi with hi | ⟨he,hik⟩ <;> rcases origin hj with hj | ⟨he',hjk⟩
  · exact unique hi hj
  · have := valid.fresh _ _ hi
    omega
  · have := valid.fresh _ _ hj
    omega
  · exact hik.trans hjk.symm

end AzizMackenzie.Records
