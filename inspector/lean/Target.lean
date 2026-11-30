import Atomless
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # End-to-end Robertson--Webb specification

A decision tree is fixed before any valuations are supplied and reads them
only through the answers to its queries. Its height is a hard query budget.
The semantics requires a legal Cut reply to exist and checks every legal
reply, including every choice in a zero-value plateau. -/

namespace AzizMackenzie.Target
open Set MeasureTheory

abbrev Point := Set.Icc (0 : ℝ) 1
def start : Point := ⟨0, by constructor <;> norm_num⟩
def finish : Point := ⟨1, by constructor <;> norm_num⟩
def cake : Set ℝ := Icc 0 1

/-- Both interval conventions are provided so outputs can cover every physical
point and be literally disjoint, even at common endpoints. -/
inductive Cell
  | closed (a b : Point)
  | openLeft (a b : Point)

def Cell.points : Cell → Set ℝ
  | .closed a b => Icc a.val b.val
  | .openLeft a b => Ioc a.val b.val

def piece : List Cell → Set ℝ
  | [] => ∅
  | c :: cs => c.points ∪ piece cs

abbrev Allocation (n : ℕ) := Fin n → List Cell

def value (μ : Measure ℝ) (a b : Point) : ℝ := μ.real (Icc a.val b.val)

def IsAllocation {n : ℕ} (μ : Fin n → Measure ℝ) (p : Allocation n) : Prop :=
  (⋃ i, piece (p i)) = cake ∧
  (∀ i j, i ≠ j → Disjoint (piece (p i)) (piece (p j))) ∧
  (∀ i j, (μ i).real (piece (p j)) ≤ (μ i).real (piece (p i)))

/-- A legal Cut starts at a previously specified point and returns a point
to its right with the requested real interval value. -/
def Answers (μ : Measure ℝ) (a : Point) (t : ℝ) (x : Point) : Prop :=
  a ≤ x ∧ value μ a x = t

/-- Nonnegative additive physical cake valuations. No normalization is needed. -/
structure Profile (n : ℕ) where
  μ : Fin n → Measure ℝ
  finite : ∀ i, IsFiniteMeasure (μ i)
  atomless : ∀ i, NoAtoms (μ i)
/-- Divisibility at the query interface follows from nonatomicity and finiteness. -/
theorem Profile.divisible {n : ℕ} (v : Profile n) (i : Fin n) (a b : Point)
    (hab : a ≤ b) (t : ℝ) (ht : 0 ≤ t) (htu : t ≤ value (v.μ i) a b) :
    ∃ x, x ≤ b ∧ Answers (v.μ i) a t x := by
  letI := v.finite i
  letI := v.atomless i
  obtain ⟨x, ⟨hax,hxb⟩, he⟩ := Atomless.finiteAtomlessCut (v.μ i) hab ht htu
  exact ⟨⟨x, a.property.1.trans hax, hxb.trans b.property.2⟩, hxb, hax, he⟩

/-- A continuation has access only to its current answer and previously
captured answers. A return may leave part of its height budget unspent. -/
inductive Program (n : ℕ) : ℕ → Type
  | done {k} (p : Allocation n) : Program n k
  | eval {k} (i : Fin n) (a b : Point) (next : ℝ → Program n k) : Program n (k+1)
  | cut {k} (i : Fin n) (a : Point) (t : ℝ) (next : Point → Program n k) : Program n (k+1)

def Verified {n : ℕ} (v : Profile n) : {k : ℕ} → Program n k → Prop
  | _, .done p => IsAllocation v.μ p
  | _, .eval i a b next => a ≤ b ∧ Verified v (next (value (v.μ i) a b))
  | _, .cut i a t next =>
    (∃ x, Answers (v.μ i) a t x) ∧
    ∀ x, Answers (v.μ i) a t x → Verified v (next x)

/-- An operational transcript counts one question at every transition. -/
inductive Runs {n : ℕ} (v : Profile n) :
    {k : ℕ} → Program n k → ℕ → Allocation n → Prop
  | done {k : ℕ} (p : Allocation n) : Runs v (.done (k := k) p) 0 p
  | eval {k : ℕ} {i a b} {next : ℝ → Program n k} {used result}
      (legal : a ≤ b) (tail : Runs v (next (value (v.μ i) a b)) used result) :
      Runs v (.eval i a b next) (used+1) result
  | cut {k : ℕ} {i a t x} {next : Point → Program n k} {used result}
      (legal : Answers (v.μ i) a t x) (tail : Runs v (next x) used result) :
      Runs v (.cut i a t next) (used+1) result

theorem run_correct {n k : ℕ} {v : Profile n} {p : Program n k}
    {used : ℕ} {result : Allocation n} (run : Runs v p used result) :
    Verified v p → used ≤ k ∧ IsAllocation v.μ result := by
  induction run with
  | done => exact fun h => ⟨Nat.zero_le _, h⟩
  | eval _ _ ih =>
    intro h
    have q := ih h.2
    exact ⟨Nat.succ_le_succ q.1, q.2⟩
  | cut legal _ ih =>
    intro h
    have q := ih (h.2 _ legal)
    exact ⟨Nat.succ_le_succ q.1, q.2⟩

theorem run_exists {n k : ℕ} (v : Profile n) (p : Program n k) :
    Verified v p → ∃ used result, Runs v p used result := by
  induction p with
  | done out => exact fun _ => ⟨_, _, Runs.done out⟩
  | eval i a b next ih =>
    intro h
    obtain ⟨_, _, run⟩ := ih _ h.2
    exact ⟨_, _, Runs.eval h.1 run⟩
  | cut i a t next ih =>
    intro h
    obtain ⟨x,hx⟩ := h.1
    obtain ⟨_, _, run⟩ := ih x (h.2 x hx)
    exact ⟨_, _, Runs.cut hx run⟩

def bound (n : ℕ) := n ^ (n ^ (n ^ (n ^ (n ^ n))))

/-- This target must be applied to the tree compiled from the revised Main.
Producing that tree and proving this property for it are separate tasks.
A mere existential claim about an unrelated tree does not identify Main. -/
def MainTarget (main : (n : ℕ) → 0 < n → Program n (bound n)) : Prop :=
  ∀ n hn (v : Profile n), Verified v (main n hn)

/-- The singleton base case returns immediately. -/
def singleton : Program 1 0 := .done (fun _ => [.closed start finish])

theorem singleton_ok (v : Profile 1) : Verified v singleton := by
  refine ⟨?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_iUnion, piece, Cell.points, Set.union_empty]
    constructor
    · rintro ⟨_,hy⟩
      exact hy
    · intro hy
      exact ⟨0,hy⟩
  · intro i j h
    exact False.elim (h (Subsingleton.elim _ _))
  · intro i j
    exact le_rfl

def split (x : Point) (leftFirst : Bool) : Allocation 2 := fun i =>
  if decide (i = 0) = leftFirst then [.closed start x] else [.openLeft x finish]

private theorem split_sets (x : Point) :
    Icc (0 : ℝ) x.val ∪ Ioc x.val 1 = cake ∧
    Disjoint (Icc (0 : ℝ) x.val) (Ioc x.val 1) := by
  constructor
  · ext y
    change (0 ≤ y ∧ y ≤ x.val ∨ x.val < y ∧ y ≤ 1) ↔ 0 ≤ y ∧ y ≤ 1
    have hx := x.property
    constructor
    · rintro (⟨hy,h⟩|⟨h,hy⟩)
      · exact ⟨hy,h.trans hx.2⟩
      · exact ⟨hx.1.trans h.le, hy⟩
    · rintro ⟨hy,hz⟩
      rcases le_or_gt y x.val with h|h
      · exact Or.inl ⟨hy,h⟩
      · exact Or.inr ⟨h,hz⟩
  · exact Set.disjoint_left.mpr (fun _ hl hr => (not_lt_of_ge hl.2) hr.1)

private theorem unionTwo (f : Fin 2 → Set ℝ) : (⋃ i, f i) = f 0 ∪ f 1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

private theorem split_ok (v : Profile 2) (x : Point) (b : Bool)
    (equal : value (v.μ 0) start x = value (v.μ 0) start finish / 2)
    (choose : (b = true ↔ 2 * value (v.μ 1) start x ≤ value (v.μ 1) start finish)) :
    IsAllocation v.μ (split x b) := by
  obtain ⟨hu,hd⟩ := split_sets x
  have sums (i : Fin 2) : (v.μ i).real (Icc 0 x.val) + (v.μ i).real (Ioc x.val 1) =
      (v.μ i).real cake := by
    letI := v.finite i
    rw [← measureReal_union hd measurableSet_Ioc, hu]
  change (v.μ 0).real (Icc 0 x.val) = (v.μ 0).real cake / 2 at equal
  change b = true ↔ 2 * (v.μ 1).real (Icc 0 x.val) ≤ (v.μ 1).real cake at choose
  have s₀ := sums 0
  have s₁ := sums 1
  cases b <;> constructor
  all_goals try
    simpa [unionTwo, split, piece, Cell.points, start, finish, union_comm] using hu
  all_goals constructor
  all_goals try
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [split, piece, Cell.points, start, finish, disjoint_comm]
  all_goals intro i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp_all [split, piece, Cell.points, start, finish] <;> linarith

/-- Four queries for unnormalized valuations: total to cutter, half Cut,
total and left-piece evaluation to chooser. -/
noncomputable def cutChoose : Program 2 4 :=
  .eval 0 start finish fun t =>
  .cut 0 start (t/2) fun x =>
  .eval 1 start finish fun z =>
  .eval 1 start x fun l =>
  .done (split x (decide (2*l ≤ z)))

theorem cutChoose_ok (v : Profile 2) : Verified v cutChoose := by
  have h : start ≤ finish := by change (0 : ℝ) ≤ 1; norm_num
  refine ⟨h, ?_, ?_⟩
  · have pos : 0 ≤ value (v.μ 0) start finish := measureReal_nonneg
    obtain ⟨x, _, hx⟩ := v.divisible 0 start finish h _ (by linarith : 0 ≤ value (v.μ 0) start finish / 2)
      (by linarith : value (v.μ 0) start finish / 2 ≤ value (v.μ 0) start finish)
    exact ⟨x,hx⟩
  · intro x hx
    exact ⟨h, hx.1, split_ok v x _ hx.2 (by simp)⟩

end AzizMackenzie.Target
