import CompileTrim
import Mathlib.Tactic

/-! Repeated physical splits on an ordered, cached residue, compiled into one
adaptive Cut/Eval tree. Each call starts from the child table returned by
the preceding call. The tail is the last input label of Core. -/

namespace AzizMackenzie.ResidueGrid
open Target

def height (n budget : ℕ) : ℕ → ℕ
  | 0 => budget
  | k+1 => height n budget k + (n+1)

theorem height_eq (n budget k : ℕ) : height n budget k = budget + k * (n+1) := by
  induction k with
  | zero => simp [height]
  | succ k ih => simp [height, ih, Nat.succ_mul, Nat.add_assoc]

abbrev Table (n : ℕ) := List (Physical.Cell n)

/-- Each piece is exactly the prefix physically removed from the preceding
residue. Its suffix becomes the next residue, so there is no implicit
lookup of the valuation profile between recursive steps. -/
inductive Chain {n : ℕ} (V : Fin n → Physical.Valuation) (i : Fin n) (t : ℝ) :
    Table n → List (Table n) → Prop
  | last (xs : Table n) (valid : Physical.TableValid V xs) (mass : Physical.amount i xs = t) :
      Chain V i t xs [xs]
  | more {xs r later} (part : Physical.Certified V i xs t r)
      (tail : Chain V i t r.right later) : Chain V i t xs (r.left :: later)

/-- Starting from a valid cached table, divide off k equal prefixes. -/
noncomputable def draw {n budget : ℕ} (i : Fin n) (t : ℝ) :
    (k : ℕ) → Table n → (List (Table n) → Program n budget) → Program n (height n budget k)
  | 0, xs, next => next [xs]
  | k+1, xs, next =>
      CompileTrim.split i xs t fun r => draw i t k r.right (fun ls => next (r.left::ls))

theorem draw_ok {n budget : ℕ} (p : Profile n) (i : Fin n) (t : ℝ) (ht : 0 ≤ t)
    (k : ℕ) (xs : Table n) (valid : Physical.TableValid (PhysicalTarget.profileVal p) xs)
    (mass : Physical.amount i xs = ((k:ℝ)+1)*t) (next : List (Table n) → Program n budget)
    (post : ∀ ls, ls.length = k+1 → Chain (PhysicalTarget.profileVal p) i t xs ls →
      Verified p (next ls)) : Verified p (draw i t k xs next) := by
  induction k generalizing xs next with
  | zero =>
    apply post [xs] rfl
    exact .last xs valid (by simpa using mass)
  | succ k ih =>
    have total : Physical.amount i xs = ((k:ℝ)+2)*t := by
      rw [mass]; push_cast; ring
    have kt := mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) ht
    have fits : t ≤ Physical.amount i xs := by rw [total]; nlinarith
    apply CompileTrim.split_ok p i xs t valid ht fits
    intro r cert
    have rem := cert.conserve i
    rw [cert.target, total] at rem
    apply ih r.right cert.rightValid (by linarith) (fun ls => next (r.left::ls))
    intro ls hlen chain
    exact post (r.left::ls) (by simp [hlen]) (.more cert chain)

noncomputable def equalParts {n budget : ℕ} (i : Fin n) (k : ℕ) (xs : Table n)
    (next : List (Table n) → Program n budget) : Program n (height n budget k) :=
  draw i (Physical.amount i xs / ((k:ℝ)+1)) k xs next

theorem equalParts_ok {n budget : ℕ} (p : Profile n) (i : Fin n) (k : ℕ) (xs : Table n)
    (valid : Physical.TableValid (PhysicalTarget.profileVal p) xs)
    (next : List (Table n) → Program n budget)
    (post : ∀ ls, ls.length = k+1 →
      Chain (PhysicalTarget.profileVal p) i (Physical.amount i xs / ((k:ℝ)+1)) xs ls →
      Verified p (next ls)) : Verified p (equalParts i k xs next) := by
  have nonneg (cs : Table n) (tbl : Physical.TableValid (PhysicalTarget.profileVal p) cs) :
      0 ≤ Physical.amount i cs := by
    induction cs with
    | nil => exact le_rfl
    | cons c cs ih =>
      have hc := tbl c (by simp)
      have ht := ih (fun d hd => tbl d (List.mem_cons_of_mem _ hd))
      change 0 ≤ c.cached i + Physical.amount i cs
      rw [hc.values i]
      exact add_nonneg ((PhysicalTarget.profileVal p i).nonneg hc.left hc.right hc.order) ht
  apply draw_ok p i _ (div_nonneg (nonneg xs valid) (by positivity)) k xs valid _ _ post
  field_simp

def support {n : ℕ} (xs : Table n) : Set ℝ :=
  IntervalLists.carrier (xs.map Physical.Cell.ends)

def covered {n : ℕ} : List (Table n) → Set ℝ
  | [] => ∅
  | xs :: rest => support xs ∪ covered rest

theorem support_subset {n : ℕ} {xs : Table n} {ls : List (Table n)}
    (mem : xs ∈ ls) : support xs ⊆ covered ls := by
  induction ls with
  | nil => simp at mem
  | cons a ls ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Set.subset_union_left
    · exact (ih h).trans Set.subset_union_right

/-- The output actually covers the exact input union, each pair of labels
shares at most an endpoint, and every assigned physical set has mass t. -/
theorem Chain.physical {n : ℕ} (p : Profile n) (i : Fin n) {t : ℝ}
    {xs : Table n} {ls : List (Table n)} (chain : Chain (PhysicalTarget.profileVal p) i t xs ls)
    (order : IntervalLists.Ordered (xs.map Physical.Cell.ends)) :
    covered ls = support xs ∧
    ls.Pairwise (fun l r => (support l ∩ support r).Subsingleton) ∧
    ∀ z ∈ ls, (p.μ i).real (support z) = t := by
  induction chain with
  | last xs good eqval =>
    refine ⟨by simp [covered], by simp, ?_⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    exact (PhysicalTarget.cached_union_value p i xs good order).symm.trans eqval
  | @more xs r later cert tail ih =>
    have parts := List.pairwise_append.mp (cert.partition.ordered order)
    obtain ⟨cover, disj, masses⟩ := ih parts.2.1
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_,disj⟩, ?_⟩
    · change support r.left ∪ covered later = _
      rw [cover]
      exact cert.partition.carrier_eq.symm
    · intro z hz
      have sub : support z ⊆ support r.right := by rw [← cover]; exact support_subset hz
      intro x hx y hy
      exact cert.partition.overlap_subsingleton order ⟨hx.1, sub hx.2⟩ ⟨hy.1, sub hy.2⟩

    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (PhysicalTarget.cached_union_value p i _ cert.leftValid parts.1).symm.trans cert.target
      · exact masses z hz

theorem Chain.valid_ordered {n : ℕ} {V : Fin n → Physical.Valuation} {i : Fin n} {t : ℝ}
    {xs : Table n} {ls : List (Table n)} (chain : Chain V i t xs ls)
    (order : IntervalLists.Ordered (xs.map Physical.Cell.ends)) :
    ∀ z ∈ ls, Physical.TableValid V z ∧ IntervalLists.Ordered (z.map Physical.Cell.ends) := by
  induction chain with
  | last xs good _ =>
    intro z hz
    exact (List.mem_singleton.mp hz) ▸ ⟨good,order⟩
  | @more xs r later cert tail ih =>
    have parts := List.pairwise_append.mp (cert.partition.ordered order)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨cert.leftValid,parts.1⟩
    · exact ih parts.2.1 z hz

/-- Entry from an unmeasured interval. The outer n Eval queries establish
the initial cache; there is no table oracle or free valuation data. -/
noncomputable def fromInterval {n budget : ℕ} (i : Fin n) (k : ℕ) (a b : Point)
    (next : List (Table n) → Program n budget) : Program n (height n budget k + n) :=
  CompileTrim.readCell a b fun c => equalParts i k [c] next

theorem fromInterval_ok {n budget : ℕ} (p : Profile n) (i : Fin n) (k : ℕ) (a b : Point)
    (ab : a ≤ b) (next : List (Table n) → Program n budget)
    (post : ∀ ls, ls.length = k+1 →
      covered ls = Set.Icc a.val b.val →
      ls.Pairwise (fun l r => (support l ∩ support r).Subsingleton) →
      (∀ z ∈ ls, (p.μ i).real (support z) = value (p.μ i) a b / ((k:ℝ)+1)) →
      Verified p (next ls)) : Verified p (fromInterval i k a b next) := by
  apply CompileTrim.readCell_ok p a b ab
  intro c ends good
  have tbl : Physical.TableValid (PhysicalTarget.profileVal p) [c] :=
    fun d hd => (List.mem_singleton.mp hd) ▸ good
  have order : IntervalLists.Ordered ([c].map Physical.Cell.ends) := by
    simp [IntervalLists.Ordered]
  have left : support [c] = Set.Icc a.val b.val := by
    simp [support, IntervalLists.carrier, ends]
  have val0 : Physical.amount i [c] = value (p.μ i) a b := by
    change c.cached i + 0 = _
    rw [add_zero, good.values i, ends]
    exact PhysicalTarget.profile_interval p i ab
  apply equalParts_ok p i k [c] tbl
  intro ls len grid
  obtain ⟨hcov, disj, masses⟩ := grid.physical p i order
  apply post ls len (hcov.trans left) disj
  simpa only [val0] using masses

end AzizMackenzie.ResidueGrid
