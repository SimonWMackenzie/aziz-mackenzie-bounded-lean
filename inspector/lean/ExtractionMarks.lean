import CompileTrim

/-! Every extraction mark on an ordered residue is an ordinary physical prefix.
The result records the value of that prefix for every agent. Thus coincident marks
can be sorted by agent order and yield empty intervening strips. -/
namespace AzizMackenzie.ExtractionMarks
open IntervalLists PhysicalTarget Target Set MeasureTheory

def region : List Interval → Set ℝ
  | [] => ∅
  | c :: cs => Ioc c.1 c.2 ∪ region cs

theorem region_mem {x : ℝ} {xs : List Interval} :
    x ∈ region xs ↔ ∃ c ∈ xs, x ∈ Ioc c.1 c.2 := by
  induction xs with
  | nil => simp [region]
  | cons c cs ih => simp [region, ih]

theorem region_closed_ae (μ : Measure ℝ) [NoAtoms μ] (xs : List Interval) :
    region xs =ᵐ[μ] carrier xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih => exact (Ioc_ae_eq_Icc (μ := μ) (a := c.1) (b := c.2)).union ih

private theorem partition_union {xs ls rs : List Interval} (h : Partition xs ls rs) :
    region xs = region ls ∪ region rs := by
  induction h with
  | start xs => simp [region]
  | pass c h ih => simp only [region, ih, union_assoc]
  | inside a x b xs hax hxb =>
    simp only [region, union_empty]
    rw [←union_assoc, Ioc_union_Ioc_eq_Ioc hax hxb]

def bound : List Interval → ℝ
  | [] => 0
  | c :: cs => max c.2 (bound cs)

private theorem end_le_bound {xs : List Interval} {c : Interval} (h : c ∈ xs) :
    c.2 ≤ bound xs := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem bound_le {xs : List Interval} {a : ℝ} (ha : 0 ≤ a)
    (ends : ∀ c ∈ xs, c.2 ≤ a) : bound xs ≤ a := by
  induction xs with
  | nil => exact ha
  | cons c cs ih =>
    exact max_le (ends c (by simp)) (ih (fun d hd => ends d (List.mem_cons_of_mem _ hd)))

theorem physical_prefix {xs ls rs : List Interval} (h : Partition xs ls rs)
    (ho : Ordered xs) (h0 : ∀ c ∈ rs, 0 ≤ c.1) :
    region ls = region xs ∩ Iic (bound ls) := by
  rw [partition_union h]
  ext x
  constructor
  · intro hl
    obtain ⟨c,hc,hx⟩ := region_mem.mp hl
    exact ⟨Or.inl hl,hx.2.trans (end_le_bound hc)⟩
  · rintro ⟨hl|hr,hx⟩
    · exact hl
    · obtain ⟨d,hd,hxd⟩ := region_mem.mp hr
      have before : bound ls ≤ d.1 := bound_le (h0 d hd) (fun c hc => h.separates ho c hc d hd)
      exact False.elim ((not_lt_of_ge (hx.trans before)) hxd.1)

structure Mark (n : ℕ) where
  agent : Fin n
  endpoint : ℝ
  values : Fin n → ℝ
  split : Physical.Result n

def capture (i : Fin n) (r : Physical.Result n) : Mark n :=
  ⟨i, bound (r.left.map Physical.Cell.ends), fun j => Physical.amount j r.left, r⟩

def Exact {n : ℕ} (p : Profile n) (xs : List (Physical.Cell n)) (b : Fin n → ℝ)
    (m : Mark n) : Prop :=
  m.values m.agent = b m.agent ∧
  (∀ j, m.values j = (p.μ j).real (region (xs.map Physical.Cell.ends) ∩ Iic m.endpoint)) ∧
  Physical.TableValid (profileVal p) m.split.left ∧ Physical.TableValid (profileVal p) m.split.right

theorem capture_exact {n : ℕ} (p : Profile n) (xs : List (Physical.Cell n))
    (ordered : Ordered (xs.map Physical.Cell.ends)) (b : Fin n → ℝ) (i : Fin n)
    (r : Physical.Result n) (hr : Physical.Certified (profileVal p) i xs (b i) r) :
    Exact p xs b (capture i r) := by
  refine ⟨hr.target,?_,hr.leftValid,hr.rightValid⟩
  have h0 : ∀ c ∈ r.right.map Physical.Cell.ends, 0 ≤ c.1 := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact (hr.rightValid d hd).left.1
  have ol := (List.pairwise_append.mp (hr.partition.ordered ordered)).1
  intro j
  letI := p.atomless j
  change Physical.amount j r.left = (p.μ j).real (region (xs.map Physical.Cell.ends) ∩ Iic (bound (r.left.map Physical.Cell.ends)))
  rw [← physical_prefix hr.partition ordered h0,
      cached_union_value p j r.left hr.leftValid ol]
  exact measureReal_congr (region_closed_ae _ _).symm

def cost (n budget : ℕ) : List (Fin n) → ℕ
  | [] => budget
  | _ :: is => cost n budget is + (n+1)

noncomputable def collect {n budget : ℕ} (xs : List (Physical.Cell n)) (b : Fin n → ℝ) :
    (is : List (Fin n)) → (List (Mark n) → Program n budget) → Program n (cost n budget is)
  | [], next => next []
  | i::is, next => CompileTrim.split i xs (b i)
      (fun r => collect xs b is (fun tail => next (capture i r :: tail)))

theorem collect_ok {n budget : ℕ} (p : Profile n) (xs : List (Physical.Cell n))
    (valid : Physical.TableValid (profileVal p) xs) (ordered : Ordered (xs.map Physical.Cell.ends))
    (b : Fin n → ℝ) (is : List (Fin n)) (legal : ∀ i ∈ is, 0 ≤ b i ∧ b i ≤ Physical.amount i xs)
    (next : List (Mark n) → Program n budget)
    (finish : ∀ ms, ms.map Mark.agent = is → (∀ m ∈ ms, Exact p xs b m) → Verified p (next ms)) :
    Verified p (collect xs b is next) := by
  induction is generalizing next with
  | nil => exact finish [] rfl (by simp)
  | cons i is ih =>
    have hi := legal i (by simp)
    apply CompileTrim.split_ok p i xs _ valid hi.1 hi.2
    intro r hr
    apply ih (fun j hj => legal j (List.mem_cons_of_mem _ hj))
    intro ms hm records
    apply finish
    · simp [capture,hm]
    · intro m member
      rcases List.mem_cons.mp member with rfl|member
      · exact capture_exact _ _ ordered b _ _ hr
      · exact records _ member

end AzizMackenzie.ExtractionMarks
