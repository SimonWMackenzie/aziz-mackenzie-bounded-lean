import GoLeftPoolQuery
import GoLeftTransaction

namespace AzizMackenzie.GoLeftPhysical
open Target Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks Set MeasureTheory
variable {n : ℕ} {J : Type*} [DecidableEq J]

structure Tables (J : Type*) (n : ℕ) where
  base : J → Fin n → Table n
  strip : J → Fin n → ℕ → Table n

structure Corresponds (t : Tables J n) (s : Snapshots J (Fin n) ℝ) (p : Profile n) : Prop where
  base_valid : ∀ j k, TableValid (profileVal p) (t.base j k)
  strip_valid : ∀ j k g, TableValid (profileVal p) (t.strip j k g)
  base_order : ∀ j k, Ordered ((t.base j k).map Cell.ends)
  strip_order : ∀ j k g, Ordered ((t.strip j k g).map Cell.ends)
  base_region : ∀ j k, area (t.base j k) = s.base j k
  strip_region : ∀ j k g, area (t.strip j k g) = s.strip j k g

namespace Tables
variable (t : Tables J n)

def front (j : J) (k : Fin n) : ℕ → Table n
  | 0 => []
  | g+1 => front j k g ++ t.strip j k g

def holding (j : J) (k : Fin n) (rank : ℕ) := t.base j k ++ t.front j k rank

def leftWeight (d : Fin n → ℕ) (k i : Fin n) (j : J) :=
  amount i (t.base j i) - amount i (t.base j k) - amount i (t.front j k (d k))

def newWeight (d : Fin n → ℕ) (k i : Fin n) (j : J) := amount i (t.strip j k (d k))

theorem amount_append (j : Fin n) (xs ys : Table n) :
    amount j (xs ++ ys) = amount j xs + amount j ys := by
  induction xs with
  | nil => simp [amount]
  | cons c xs ih => simp [amount,ih,add_assoc]

theorem area_append (xs ys : Table n) : area (xs ++ ys) = area xs ∪ area ys := by
  induction xs with
  | nil => simp [area,region]
  | cons c cs ih =>
    change Ioc c.ends.1 c.ends.2 ∪ area (cs ++ ys) = (Ioc c.ends.1 c.ends.2 ∪ area cs) ∪ area ys
    rw [ih,union_assoc]

theorem front_geometry {p : Profile n} {s : Snapshots J (Fin n) ℝ} (h : Corresponds t s p)
    (j : J) (k : Fin n) (g : ℕ) : area (t.front j k g) = stripPrefix (s.strip j k) g := by
  induction g with
  | zero => rfl
  | succ g ih => rw [front,area_append,ih,h.strip_region,stripPrefix]

theorem front_value {p : Profile n} {s : Snapshots J (Fin n) ℝ} (h : Corresponds t s p)
    (i : Fin n) (j : J) (k : Fin n) (g : ℕ) :
    amount i (t.front j k g) = (p.μ i).real (stripPrefix (s.strip j k) g) := by
  letI := p.finite i
  induction g with
  | zero => simp [front,amount,stripPrefix]
  | succ g ih =>
    rw [front,amount_append,ih,value_area p i _ (h.strip_valid j k g) (h.strip_order j k g),
      h.strip_region,stripPrefix,measureReal_union (prefix_disjoint_next (s.strips_disjoint j k) g)
        (s.strip_meas j k g)]

theorem held_geometry {p : Profile n} {s : Snapshots J (Fin n) ℝ} (h : Corresponds t s p)
    (j : J) (k : Fin n) (rank : ℕ) : area (t.holding j k rank) = s.held j k rank := by
  rw [holding,area_append,h.base_region,t.front_geometry h]
  rfl

theorem left_correct {p : Profile n} {s : Snapshots J (Fin n) ℝ} (h : Corresponds t s p)
    (x : Holdings J (Fin n) ℝ) (k i : Fin n) (j : J) :
    t.leftWeight x.depth k i j = remaining s p.μ x k i j := by
  unfold leftWeight remaining
  rw [value_area p i _ (h.base_valid j i) (h.base_order j i),
    value_area p i _ (h.base_valid j k) (h.base_order j k),h.base_region,h.base_region,t.front_value h]

theorem new_correct {p : Profile n} {s : Snapshots J (Fin n) ℝ} (h : Corresponds t s p)
    (x : Holdings J (Fin n) ℝ) (k i : Fin n) (j : J) :
    t.newWeight x.depth k i j = newStrip s p.μ x k i j :=
  (value_area p i _ (h.strip_valid j k _) (h.strip_order j k _)).trans
    (congrArg (p.μ i).real (h.strip_region j k _))

/-- Finite output cells carrying the actual set of a measured table. Representation
allows endpoints at cuts to occur only once in the final allocation. -/
noncomputable def asCells (xs : Table n) : List Target.Cell :=
  ResidueLift.cells (ResidueLift.fromTable (fun _ => false) xs)

theorem cells_area (p : Profile n) (xs : Table n) (v : TableValid (profileVal p) xs) :
    piece (asCells xs) = area xs := virtual_region p xs v

noncomputable def feeRows {s : Snapshots J (Fin n) ℝ} {x : Holdings J (Fin n) ℝ}
    (turn : Turn s x) := (turn.plan (t.leftWeight x.depth turn.label)
      (t.newWeight x.depth turn.label)).secondSet

noncomputable def pay {s : Snapshots J (Fin n) ℝ} {x : Holdings J (Fin n) ℝ}
    (turn : Turn s x) {b q : ℕ} (next : Allocation (x.depth turn.label+1) → Program n b)
    (child : Program (x.depth turn.label+1) q) : Program n (q*2+b) :=
  dividePool turn.players (t.feeRows turn) (fun j => t.strip j turn.label (x.depth turn.label)) next child

theorem pay_ok {s : Snapshots J (Fin n) ℝ} {x : Holdings J (Fin n) ℝ} {p : Profile n}
    (turn : Turn s x) (h : Corresponds t s p) (locations : SeparatedRows s)
    {b q : ℕ} (next : Allocation (x.depth turn.label+1) → Program n b)
    (child : Program (x.depth turn.label+1) q) (ok : ∀ w, Verified w child)
    (after : ∀ a, Main.Division (pool (turn.exactPlan p.μ).secondSet
      (fun j => s.strip j turn.label (x.depth turn.label))) (fun i => piece (a i)) →
      Main.EnvyFree (fun i => p.μ (turn.players i)) (fun i => piece (a i)) → Verified p (next a)) :
    Verified p (t.pay turn next child) := by
  letI : ∀ i, IsFiniteMeasure (p.μ i) := p.finite
  have rows : t.feeRows turn = (turn.exactPlan p.μ).secondSet :=
    (turn.plan_from_cache p.μ _ _ (t.left_correct h x turn.label) (t.new_correct h x turn.label)).2.1

  refine dividePool_ok p turn.players _ _ (fun j _ => h.strip_valid j _ _) (fun j _ => h.strip_order j _ _) ?_ next child ok ?_
  · simpa only [h.strip_region] using shared_separate s locations (t.feeRows turn) turn.label turn.pending
  · intro a div fair
    rw [rows] at div
    simp only [h.strip_region] at div
    exact after a div fair
end Tables
end AzizMackenzie.GoLeftPhysical


