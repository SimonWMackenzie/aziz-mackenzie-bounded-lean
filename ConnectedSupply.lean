import ConnectedHoldings
import ConnectedPacking
import ConnectedOffers

namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget IntervalLists SuffixCut ExtractionMarks Set
variable {n : ℕ}

theorem singleton_of_mem {α : Type} {xs : List α} {c : α} (h : c ∈ xs) (len : xs.length ≤ 1) :
    xs = [c] := by
  cases xs with
  | nil => cases h
  | cons q qs =>
    cases qs with
    | nil => simp at h; rw [h]
    | cons => simp at len

theorem occupied_mass_le {p : Profile n} {t s} (g : GoodState p t s) (i : Fin n) (empty : s i = none)
    (q : Point × Point) (hq : q ∈ occupiedIntervals s) : (profileVal p i).mass q.1 q.2 ≤ t i := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  have vc := inv_valid g c hc
  obtain ⟨j,hj⟩ := mem_raw.mp ((PoolTables.mem_norm _ _).mp hc).1
  cases selected : s j with
  | none => simp [held,selected] at hj
  | some x =>
    have member : c ∈ x := by simpa [held,selected] using hj
    have eq := singleton_of_mem member (g.shaped j x selected).2
    have cap := g.comparisons i j x selected
    have cash : (profileVal p i).mass (endpointsOf c).1 (endpointsOf c).2 = c.cached i := by
      simp [endpointsOf,pin_eq _ vc.left,pin_eq _ vc.right,vc.values]
    rw [cash]
    simpa [Connected.reserve,empty,eq,amount] using cap

theorem occupied_inside {p : Profile n} {t s} (g : GoodState p t s) (i : Fin n) (x : Table n)
    (hx : s i = some x) {z : ℝ} (inside : z ∈ area x) :
    ∃ q ∈ occupiedIntervals s, z ∈ half q := by
  obtain ⟨e,he,hz⟩ := region_mem.mp inside
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  have rawMem : c ∈ raw s := mem_raw.mpr ⟨i,by simpa [held,hx] using hc⟩
  have positive : c.ends.1 < c.ends.2 := hz.1.trans_le hz.2
  have inv : c ∈ inventory s := (PoolTables.mem_norm _ _).mpr ⟨rawMem,positive⟩
  exact ⟨_,List.mem_map.mpr ⟨c,inv,rfl⟩,pair_geometry (inv_valid g c inv) ▸ hz⟩

noncomputable def gapList (s : Holdings n) := gaps Target.finish Target.start (occupiedIntervals s)
def areaCell (c : Physical.Cell n) := area [c]

theorem gap_areas {s : Holdings n} {xs : List (Physical.Cell n)}
    (eqs : xs.map Cell.ends = (gapList s).map (fun g => (g.1.val,g.2.val))) :
    xs.map areaCell = (gapList s).map half := by
  have eq := congrArg (List.map (fun e : Interval => Ioc e.1 e.2)) eqs
  have cells : areaCell (n:=n) = fun c => Ioc c.ends.1 c.ends.2 := by
    funext c
    simp [areaCell,area,region]
  rw [cells]
  simpa [List.map_map,Function.comp_def] using eq

theorem gap_apart {p : Profile n} {t s} (g : GoodState p t s) {xs : List (Physical.Cell n)}
    (eqs : xs.map Cell.ends = (gapList s).map (fun g => (g.1.val,g.2.val))) :
    xs.Pairwise (fun c d => Disjoint (area [c]) (area [d])) ∧
    ∀ i x, s i = some x → ∀ c ∈ xs, Disjoint (area x) (area [c]) := by
  obtain ⟨among,others⟩ := gaps_apart (inventory_sorted g)
  have eq := gap_areas eqs
  constructor
  · apply (List.pairwise_map (f:=areaCell) (R:=Disjoint)).mp
    rw [eq]
    exact List.pairwise_map.mpr among
  · intro i x hx c hc
    have inList : areaCell c ∈ (gapList s).map half := eq ▸ List.mem_map_of_mem (f:=areaCell) hc
    obtain ⟨y,hy,same⟩ := List.mem_map.mp inList
    apply disjoint_left.mpr
    intro z hz hgap
    obtain ⟨q,hq,hzq⟩ := occupied_inside g i x hx hz
    exact disjoint_left.mp (others y hy q hq) (same ▸ hgap) hzq

theorem sum_upper {α : Type} (ls : List α) (f : α → ℝ) (u : ℝ) (h : ∀ x ∈ ls, f x ≤ u) :
    (ls.map f).sum ≤ ls.length*u := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [h a List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem actual_count {p : Profile n} {t s} (g : GoodState p t s) (i : Fin n) (empty : s i = none)
    (pos : 0 < t i) (full : (profileVal p i).mass Target.start Target.finish = 3*n*t i)
    (xs : List (Physical.Cell n)) (v : TableValid (profileVal p) xs)
    (coords : xs.map Cell.ends = (gapList s).map (fun g => (g.1.val,g.2.val))) :
    n ≤ portions i (t i) xs ∧ portions i (t i) xs ≤ 3*n := by
  let hs := occupiedIntervals s
  let mass := fun q : Point × Point => (profileVal p i).mass q.1 q.2
  have hlen := congrArg List.length coords
  simp only [List.length_map,gapList,gapCount] at hlen
  have kSmall : hs.length < n := by simpa [hs,occupiedIntervals] using available_space g i empty
  have positive (q : Point × Point) (hq : q ∈ hs) : 0 ≤ mass q :=
    (profileVal p i).nonneg q.1.property q.2.property ((held_bounds (inventory_sorted g) q hq).2.1)
  have whole := gap_mass (profileVal p i) Target.finish Target.start hs
  rw [full] at whole
  apply pack_actual p i (t i) pos hs.length xs v kSmall hlen.le (hs.map mass).sum
  · exact List.sum_nonneg (by intro x hx; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx; exact positive q hq)
  · exact sum_upper hs mass _ (occupied_mass_le g i empty)
  · rw [measured_gap_sum p i (gapList s) xs v coords]
    exact whole.symm

end AzizMackenzie.ConnectedCuts

