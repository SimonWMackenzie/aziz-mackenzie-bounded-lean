import ConnectedGapOrder
import ConnectedOffer
import CoreDistribution
import PoolTables
import Connected

namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget IntervalLists Set SuffixCut ExtractionMarks
variable {n : ℕ}

abbrev Holdings (n : ℕ) := Fin n → Option (Table n)
abbrev GoodState (p : Profile n) (t : Fin n → ℝ) (s : Holdings n) :=
  Connected.Good (fun i a => amount i a) t (fun a => TableValid (profileVal p) a ∧ a.length ≤ 1) area s

def held (s : Holdings n) (i : Fin n) : Table n := (s i).getD []
def raw (s : Holdings n) := (List.finRange n).flatMap (held s)
noncomputable def inventory (s : Holdings n) := PoolTables.normalize (raw s)

noncomputable def pin (x : ℝ) : Point := if h : x ∈ UnitCake then ⟨x,h⟩ else Target.start
theorem pin_eq (x : ℝ) (h : x ∈ UnitCake) : (pin x).val = x := by simp [pin,h]
noncomputable def endpointsOf (c : Physical.Cell n) : Point × Point := (pin c.ends.1,pin c.ends.2)
noncomputable def occupiedIntervals (s : Holdings n) := (inventory s).map endpointsOf

theorem held_shape {p : Profile n} {t s} (h : GoodState p t s) (i : Fin n) :
    TableValid (profileVal p) (held s i) ∧ (held s i).length ≤ 1 := by
  cases e : s i with
  | none => simp [held,e,TableValid]
  | some q => simpa [held,e] using h.shaped i q e

theorem mem_raw {s : Holdings n} {c : Physical.Cell n} :
    c ∈ raw s ↔ ∃ i, c ∈ held s i := by simp [raw]

theorem inv_valid {p : Profile n} {t s} (h : GoodState p t s) : TableValid (profileVal p) (inventory s) := by
  apply PoolTables.valid
  intro c hc
  obtain ⟨i,hi⟩ := mem_raw.mp hc
  exact (held_shape h i).1 c hi

theorem cell_inside {q : Table n} {c : Physical.Cell n} (hc : c ∈ q) :
    PoolTables.cellArea c ⊆ area q := fun _ hx => region_mem.mpr ⟨c.ends,List.mem_map.mpr ⟨c,hc,rfl⟩,hx⟩

theorem raw_apart {p : Profile n} {t s} (g : GoodState p t s) :
    (raw s).Pairwise (fun c d => Disjoint (PoolTables.cellArea c) (PoolTables.cellArea d)) := by
  let keys := List.finRange n
  have build (ls : List (Fin n)) (nd : ls.Nodup) :
      (ls.flatMap (held s)).Pairwise (fun c d => Disjoint (PoolTables.cellArea c) (PoolTables.cellArea d)) := by
    induction ls with
    | nil => simp
    | cons i rest ih =>
      obtain ⟨notIn,tail⟩ := List.nodup_cons.mp nd
      rw [List.flatMap_cons,List.pairwise_append]
      refine ⟨?_,ih tail,?_⟩
      · exact PoolTables.component_disjoint _ (order_of_one _ (held_shape g i).2)
      · intro c hc d hd
        obtain ⟨j,hj,hd⟩ := List.mem_flatMap.mp hd
        have ne : i ≠ j := fun eq => notIn (eq ▸ hj)
        cases a : s i with
        | none => simp [held,a] at hc
        | some x =>
          cases b : s j with
          | none => simp [held,b] at hd
          | some y =>
            exact ((g.separate i j x y ne a b).mono_left (cell_inside (by simpa [held,a] using hc))).mono_right
              (cell_inside (by simpa [held,b] using hd))
  exact build _ (List.nodup_finRange n)

theorem available_space {p : Profile n} {t s} (g : GoodState p t s) (i : Fin n) (empty : s i = none) :
    (inventory s).length < n := by
  have bound (ls : List (Fin n)) : (ls.flatMap (held s)).length ≤ (ls.filter (· != i)).length := by
    induction ls with
    | nil => simp
    | cons a ls ih =>
      by_cases e : a = i
      · subst a
        simpa [held,empty] using ih
      · have le := (held_shape g a).2
        simp only [List.length_flatMap] at ih
        simp [List.filter_cons,e]
        omega
  have cut : ((List.finRange n).filter (· != i)).length < (List.finRange n).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨i,by simp,by simp⟩
  have shrink : (inventory s).length ≤ (raw s).length := by
    simpa [inventory,PoolTables.normalize,PoolTables.nonemptyCells] using
      (List.length_filter_le (fun (c : Physical.Cell n) => decide (c.ends.1 < c.ends.2)) (raw s))
  simpa using (shrink.trans (bound _)).trans_lt cut

theorem pair_geometry {p : Profile n} {c : Physical.Cell n} (valid : c.Valid (profileVal p)) :
    half (endpointsOf c) = PoolTables.cellArea c := by
  simp [half,endpointsOf,PoolTables.cellArea,pin_eq _ valid.left,pin_eq _ valid.right]

theorem track_of_list {a b : Point} (hs : List (Point × Point))
    (before : hs.Pairwise (fun c d => c.2 ≤ d.1))
    (edges : ∀ h ∈ hs, a ≤ h.1 ∧ h.1 ≤ h.2 ∧ h.2 ≤ b) (ab : a ≤ b) : track b a hs := by
  induction hs generalizing a with
  | nil => exact ab
  | cons h hs ih =>
    obtain ⟨start,inc,last⟩ := edges h List.mem_cons_self
    obtain ⟨now,tail⟩ := List.pairwise_cons.mp before
    exact ⟨start,inc,ih tail (fun t ht => ⟨now t ht,(edges t (List.mem_cons_of_mem _ ht)).2⟩) last⟩

theorem inventory_sorted {p : Profile n} {t s} (g : GoodState p t s) :
    track Target.finish Target.start (occupiedIntervals s) := by
  let xs := inventory s
  have good := inv_valid g
  have mapEnds : (xs.map endpointsOf).map (fun q => (q.1.val,q.2.val)) = xs.map Cell.ends := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    exact Prod.ext (pin_eq _ (good c hc).left) (pin_eq _ (good c hc).right)
  have ord := PoolTables.sorted (raw s) (raw_apart g)
  apply track_of_list
  · apply (List.pairwise_map (f:=fun q : Point × Point => (q.1.val,q.2.val))
      (R:=fun c d : Interval => c.2 ≤ d.1)).mp
    change Ordered ((xs.map endpointsOf).map (fun q => (q.1.val,q.2.val)))
    rw [mapEnds]
    exact ord
  · intro q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    have vc := good c hc
    exact ⟨(pin c.ends.1).property.1,by
      change (pin c.ends.1).val ≤ (pin c.ends.2).val
      rw [pin_eq _ vc.left,pin_eq _ vc.right]
      exact vc.order,(pin c.ends.2).property.2⟩
  · norm_num [Target.start,Target.finish]

end AzizMackenzie.ConnectedCuts

