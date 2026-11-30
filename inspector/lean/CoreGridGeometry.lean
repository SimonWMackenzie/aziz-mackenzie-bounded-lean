import ResidueGrid
import ExtractionTables

namespace AzizMackenzie.CoreGridGeometry
open Target Physical PhysicalTarget SuffixCut ExtractionMarks IntervalLists Set
variable {n : ℕ}

def areas : List (Table n) → Set ℝ
  | [] => ∅
  | p::ps => area p ∪ areas ps

theorem area_member {z : ℝ} {ls : List (Table n)} :
    z ∈ areas ls ↔ ∃ p ∈ ls, z ∈ area p := by
  induction ls with
  | nil => simp [areas]
  | cons p ps ih => simp [areas,ih]

theorem partition_area {xs ls rs : List Interval} (h : Partition xs ls rs) :
    region xs = region ls ∪ region rs := by
  induction h with
  | start xs => simp [region]
  | pass c h ih => simp only [region,ih,union_assoc]
  | inside a x b xs hax hxb =>
    simp only [region,union_empty]
    rw [←union_assoc,Ioc_union_Ioc_eq_Ioc hax hxb]

theorem grid_area {R : Fin n → Valuation} {i t} {xs : Table n} {pieces}
    (h : ResidueGrid.Chain R i t xs pieces) : area xs = areas pieces := by
  induction h with
  | last => simp [areas]
  | more split tail ih => exact (partition_area split.partition).trans (congrArg (_ ∪ ·) ih)

theorem grid_disjoint {R : Fin n → Valuation} {i t} {xs : Table n} {pieces}
    (h : ResidueGrid.Chain R i t xs pieces) (ord : Ordered (xs.map Cell.ends)) :
    pieces.Pairwise fun a b => Disjoint (area a) (area b) := by
  induction h with
  | last => simp
  | more split tail ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (List.pairwise_append.mp (split.partition.ordered ord)).2.1⟩
    intro a ha
    apply (partition_areas_disjoint split.partition ord).mono_right
    intro z hz
    change z ∈ area _
    rw [grid_area tail]
    exact area_member.mpr ⟨a,ha,hz⟩

theorem grid_lower_bound {R : Fin n → Valuation} {i t} {xs : Table n} {pieces}
    (h : ResidueGrid.Chain R i t xs pieces) (lb : ℝ)
    (lower : ∀ c ∈ xs.map Cell.ends, lb ≤ c.1) :
    ∀ p ∈ pieces, ∀ c ∈ p.map Cell.ends, lb ≤ c.1 := by
  induction h with
  | last =>
    intro p hp
    exact List.mem_singleton.mp hp ▸ lower
  | more split tail ih =>
    intro p hp c hc
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact split.partition.lowerBound lb lower c (List.mem_append_left _ hc)
    · exact ih (fun d hd => split.partition.lowerBound lb lower d (List.mem_append_right _ hd)) p hrest c hc

def Precedes (l r : Table n) := ∀ a ∈ l.map Cell.ends, ∀ b ∈ r.map Cell.ends, a.2 ≤ b.1

theorem grid_order {R : Fin n → Valuation} {i t} {xs : Table n} {pieces}
    (h : ResidueGrid.Chain R i t xs pieces) (ord : Ordered (xs.map Cell.ends)) :
    pieces.Pairwise Precedes := by
  induction h with
  | last => simp
  | more split tail ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (List.pairwise_append.mp (split.partition.ordered ord)).2.1⟩
    intro p hp a ha
    exact grid_lower_bound tail a.2 (fun b hb => split.partition.separates ord a ha b hb) p hp

theorem upper_split {xs ls rs : List Interval} (h : Partition xs ls rs) (u : ℝ)
    (endpoints : ∀ c ∈ xs, c.2 ≤ u) : ∀ c ∈ ls ++ rs, c.2 ≤ u := by
  induction h with
  | start => exact endpoints
  | pass c p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | rest
    · exact endpoints _ List.mem_cons_self
    · exact ih (fun d hd => endpoints _ (List.mem_cons_of_mem _ hd)) _ rest
  | inside a x b xs lo hi =>
    intro c hc
    change c ∈ (a,x)::(x,b)::xs at hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact hi.trans (endpoints _ List.mem_cons_self)
    · exact endpoints (a,b) List.mem_cons_self
    · exact endpoints _ (List.mem_cons_of_mem _ hc)

/-- Prefixes retained from two originally ordered grid pieces inherit the
same left-to-right ordering, including components of zero length. -/
theorem prefix_precedes {p q l r u v : Table n} (ord : Precedes p q)
    (left : Partition (p.map Cell.ends) (l.map Cell.ends) (r.map Cell.ends))
    (right : Partition (q.map Cell.ends) (u.map Cell.ends) (v.map Cell.ends)) : Precedes l u := by
  intro a ha b hb
  exact right.lowerBound a.2 (fun d hd => upper_split left d.1
    (fun e he => ord e he d hd) a (List.mem_append_left _ ha)) b (List.mem_append_left _ hb)

end AzizMackenzie.CoreGridGeometry

