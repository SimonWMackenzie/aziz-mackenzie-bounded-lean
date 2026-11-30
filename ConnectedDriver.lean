import ConnectedRound

namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget IntervalLists Set SuffixCut ExtractionMarks MeasureTheory
variable {n b : ℕ}

/-- The requested guarantee allows residue. All physical shares belong to
the unit interval, are intervals themselves, and satisfy the raw measure inequalities. -/
structure PartialResult (p : Profile n) (a : Allocation n) : Prop where
  cake : ∀ i, Target.piece (a i) ⊆ Target.cake
  connected : ∀ i, IsPreconnected (Target.piece (a i))
  nonempty : ∀ i, (Target.piece (a i)).Nonempty
  separate : ∀ i j, i ≠ j → Disjoint (Target.piece (a i)) (Target.piece (a j))
  floor : ∀ i, (p.μ i).real Target.cake / (3*n) ≤ (p.μ i).real (Target.piece (a i))
  envy : ∀ i j, (p.μ i).real (Target.piece (a j)) ≤ (p.μ i).real (Target.piece (a i))

noncomputable def physicalOutput (s : Holdings n) : Allocation n := fun i =>
  (held s i).map (fun c => Target.Cell.openLeft (pin c.ends.1) (pin c.ends.2))

theorem physicalOutput_area {p : Profile n} {price s} (g : GoodState p price s) (i : Fin n) :
    Target.piece (physicalOutput s i) = area (held s i) := by
  have eq (xs : Table n) (valid : TableValid (profileVal p) xs) :
      Target.piece (xs.map (fun c => Target.Cell.openLeft (pin c.ends.1) (pin c.ends.2))) = area xs := by
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      have good := valid c List.mem_cons_self
      change Ioc (pin c.ends.1).val (pin c.ends.2).val ∪ _ = Ioc c.ends.1 c.ends.2 ∪ _
      rw [pin_eq _ good.left,pin_eq _ good.right,ih (fun d hd => valid d (List.mem_cons_of_mem c hd))]
      rfl
  exact eq _ (held_shape g i).1

theorem output_good {p : Profile n} {price s} (g : GoodState p price s)
    (prices : ∀ i, price i = (p.μ i).real Target.cake / (3*n))
    (positive : ∀ i, 0 < price i)
    (all : ∀ i, Connected.Holds s i) : PartialResult p (physicalOutput s) := by
  have assigned (i : Fin n) : s i = some (held s i) := by
    obtain ⟨x,h⟩ := all i
    simp [held,h]
  have rawValue (i j : Fin n) : (p.μ i).real (Target.piece (physicalOutput s j)) = amount i (held s j) := by
    rw [physicalOutput_area g]
    exact (value_area p i _ (held_shape g j).1 (order_of_one _ (held_shape g j).2)).symm
  constructor
  · intro i x hx
    rw [physicalOutput_area g] at hx
    obtain ⟨e,he,inside⟩ := region_mem.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have valid := (held_shape g i).1 c hc
    exact ⟨valid.left.1.trans inside.1.le,inside.2.trans valid.right.2⟩
  · intro i
    rw [physicalOutput_area g]
    have len := (held_shape g i).2
    cases e : held s i with
    | nil => exact isPreconnected_empty
    | cons c cs =>
      have tail : cs = [] := List.length_eq_zero_iff.mp (by simp only [e,List.length_cons] at len; omega)
      simp [tail,area,region,isPreconnected_Ioc]
  · intro i
    by_contra no
    have empty := Set.not_nonempty_iff_eq_empty.mp no
    have val := rawValue i i
    rw [empty] at val
    have lt := (positive i).trans_le (g.floor _ _ (assigned i))
    simp only [measureReal_empty] at val
    linarith
  · intro i j ne
    rw [physicalOutput_area g,physicalOutput_area g]
    exact g.separate i j _ _ ne (assigned i) (assigned j)
  · intro i
    rw [rawValue,←prices]
    exact g.floor _ _ (assigned i)
  · intro i j
    rw [rawValue,rawValue]
    simpa [Connected.reserve,assigned i] using g.comparisons i j _ (assigned j)

def visitsCost (n b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => visitsCost n b k + turnCost n

theorem visitsCost_eq (n b k : ℕ) : visitsCost n b k = b+k*turnCost n := by
  induction k with
  | zero => simp [visitsCost]
  | succ k ih => simp only [visitsCost,ih,Nat.succ_mul,Nat.add_assoc]

noncomputable def visit (price : Fin n → ℝ) (next : Holdings n → Program n b) :
    (agents : List (Fin n)) → Holdings n → Program n (visitsCost n b agents.length)
  | [],s => next s
  | i::is,s => round price s i (.done (fun _ => [])) (visit price next is)

theorem visit_ok (p : Profile n) (two : 2 ≤ n) (price : Fin n → ℝ)
    (pos : ∀ i, 0<price i)
    (total : ∀ i, (profileVal p i).mass Target.start Target.finish = 3*n*price i)
    (agents : List (Fin n)) (s : Holdings n) (g : GoodState p price s)
    (next : Holdings n → Program n b)
    (post : ∀ u, GoodState p price u →
      (∀ j, Connected.Holds s j ∨ j∈agents → Connected.Holds u j) → Verified p (next u)) :
    Verified p (visit price next agents s) := by
  induction agents generalizing s with
  | nil => exact post _ g (fun j hj => hj.resolve_right (by simp))
  | cons i ls ih =>
    apply round_ok p two price s i (pos _) (total _) g
    intro u good hold
    apply ih u good
    intro z finished remained
    apply post z finished
    intro j h
    rcases h with was | current
    · exact remained j (.inl (hold j (.inl was)))
    · rcases List.mem_cons.mp current with e|part
      · exact remained j (.inl (hold j (.inr e)))
      · exact remained j (.inr part)

end AzizMackenzie.ConnectedCuts

