import ResidueGrid

/-! Half-open physical cells supply literal disjointness. The point zero
can be reinstated in a final holding without changing any observer value. -/
namespace AzizMackenzie.FourSets
open Set MeasureTheory Target IntervalLists
abbrev A := Fin 4
abbrev Table := List (Physical.Cell 4)

def unionCells : List Interval → Set ℝ
  | [] => ∅
  | c :: cs => Ioc c.1 c.2 ∪ unionCells cs

def points (xs : Table) := unionCells (xs.map Physical.Cell.ends)

theorem member {x : ℝ} {xs : List Interval} :
    x ∈ unionCells xs ↔ ∃ c ∈ xs, c.1 < x ∧ x ≤ c.2 := by
  induction xs with
  | nil => simp [unionCells]
  | cons c tail ih => simp [unionCells,ih,Set.mem_Ioc]

theorem union_append (a b : List Interval) : unionCells (a++b) = unionCells a ∪ unionCells b := by
  induction a with
  | nil => simp [unionCells]
  | cons c tail ih => simp only [List.cons_append,unionCells,ih,Set.union_assoc]

theorem pts_append (a b : Table) : points (a++b) = points a ∪ points b := by
  simp [points,union_append]

theorem measurable (a : Table) : MeasurableSet (points a) := by
  induction a with
  | nil => exact MeasurableSet.empty
  | cons c xs ih => exact measurableSet_Ioc.union ih

theorem same_mass (P : Profile 4) (i : A) (xs : Table)
    (valid : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (ord : Ordered (xs.map Physical.Cell.ends)) :
    Physical.amount i xs = (P.μ i).real (points xs) := by
  rw [PhysicalTarget.cached_union_value P i xs valid ord]
  letI := P.atomless i
  apply measureReal_congr
  have ae (cells : List Interval) : carrier cells =ᵐ[P.μ i] unionCells cells := by
    induction cells with
    | nil => rfl
    | cons c tail ih => exact (Ioc_ae_eq_Icc.symm).union ih
  exact ae _

theorem split_cover {xs l r : List Interval} (h : Partition xs l r) :
    unionCells l ∪ unionCells r = unionCells xs := by
  induction h with
  | start xs => simp [unionCells]
  | pass c h ih => simpa only [unionCells,Set.union_assoc] using congrArg (Ioc c.1 c.2 ∪ ·) ih
  | inside a x b tail ax xb =>
    simp only [unionCells,Set.union_empty]
    rw [←Set.union_assoc,Ioc_union_Ioc_eq_Ioc ax xb]

theorem split_disjoint {xs l r : List Interval} (h : Partition xs l r) (ord : Ordered xs) :
    Disjoint (unionCells l) (unionCells r) := by
  apply Set.disjoint_left.mpr
  intro x h1 h2
  obtain ⟨c,hc,_,xc⟩ := member.mp h1
  obtain ⟨d,hd,dx,_⟩ := member.mp h2
  exact (not_lt_of_ge (xc.trans (h.separates ord c hc d hd))) dx

def allPoints : List Table → Set ℝ
  | [] => ∅
  | t :: ts => points t ∪ allPoints ts

theorem within_list {xs : List Table} {t : Table} (inList : t ∈ xs) : points t ⊆ allPoints xs := by
  induction xs with
  | nil => contradiction
  | cons h tail ih =>
    rcases List.mem_cons.mp inList with rfl|mem
    · exact Set.subset_union_left
    · exact (ih mem).trans Set.subset_union_right

theorem grid_disjoint {V : A → Physical.Valuation} {i : A} {t : ℝ} {xs : Table}
    {ls : List Table} (chain : ResidueGrid.Chain V i t xs ls) (ord : Ordered (xs.map Physical.Cell.ends)) :
    allPoints ls = points xs ∧ ls.Pairwise (fun a b => Disjoint (points a) (points b)) := by
  induction chain with
  | last xs val eqv => simp [allPoints]
  | @more xs r later cut h ih =>
    have sorted := (List.pairwise_append.mp (cut.partition.ordered ord)).2.1
    obtain ⟨cover,pairs⟩ := ih sorted
    refine ⟨?_,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
    · change points r.left ∪ allPoints later = _
      rw [cover]
      exact split_cover cut.partition
    · intro s hs
      apply (split_disjoint cut.partition ord).mono_right
      change points s ⊆ points r.right
      rw [←cover]
      exact within_list hs

theorem append_masses (i : A) (a b : Table) :
    Physical.amount i (a++b) = Physical.amount i a + Physical.amount i b := by
  induction a with
  | nil => simp [Physical.amount]
  | cons c tail ih => simp [Physical.amount,ih,add_assoc]

theorem grid_amount {V : A → Physical.Valuation} {i : A} {t : ℝ} {xs : Table}
    {ls : List Table} (chain : ResidueGrid.Chain V i t xs ls) (observer : A) :
    (ls.map (Physical.amount observer)).sum = Physical.amount observer xs := by
  induction chain with
  | last => simp
  | @more xs r later cut h ih => simpa [ih] using cut.conserve observer

end AzizMackenzie.FourSets

