import ConnectedOffer
import ConnectedSurvey

namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks CoreGridGeometry Set
variable {n : ℕ}

theorem sliced_inside {p : Profile n} {i t xs out tail} (h : Sliced p i t xs out tail) :
    ∀ y ∈ out, area y ⊆ area xs := by
  induction h with
  | stop => simp
  | cut part rest ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | more
    · exact (show area _ = _ ∪ _ from partition_area part.partition) ▸ subset_union_left
    · exact (ih y more).trans ((show area _ = _ ∪ _ from partition_area part.partition) ▸ subset_union_right)

theorem sliced_apart {p : Profile n} {i t xs out tail} (h : Sliced p i t xs out tail)
    (ord : Ordered (xs.map Cell.ends)) : out.Pairwise (fun a b => Disjoint (area a) (area b)) := by
  induction h with
  | stop => simp
  | cut part tail ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (List.pairwise_append.mp (part.partition.ordered ord)).2.1⟩
    intro y hy
    exact (partition_areas_disjoint part.partition ord).mono_right (sliced_inside tail y hy)

def outputs (ys : List (Batch n)) : List (Table n) := ys.flatMap Batch.pieces

structure OfferPool (p : Profile n) (i : Fin n) (price : ℝ) (cells : List (Physical.Cell n))
    (ps : List (Table n)) : Prop where
  count : ps.length = (cells.map (fun x => ConnectedCuts.count i price [x])).sum
  shape : ∀ q ∈ ps, TableValid (profileVal p) q ∧ q.length ≤ 1 ∧ amount i q = price
  inside : ∀ q ∈ ps, ∃ c ∈ cells, area q ⊆ area [c]
  apart : ps.Pairwise (fun x y => Disjoint (area x) (area y))

theorem makePool {p : Profile n} {i price cells ys}
    (cuts : List.Forall₂ (fun (c : Physical.Cell n) (y : Batch n) =>
      y.pieces.length = count i price [c] ∧ Sliced p i price [c] y.pieces y.tail) cells ys)
    (apart : cells.Pairwise (fun c d => Disjoint (area [c]) (area [d]))) :
    OfferPool p i price cells (outputs ys) := by
  induction cuts with
  | nil => constructor <;> simp [outputs]
  | @cons c y cs ys here later ih =>
    obtain ⟨count,cut⟩ := here
    obtain ⟨front,tail⟩ := List.pairwise_cons.mp apart
    have rest := ih tail
    have each := (geometry cut (by simp)).1
    have within := sliced_inside cut
    change OfferPool p i price (c::cs) (y.pieces++outputs ys)
    refine ⟨by simp [count,rest.count],?_,?_,List.pairwise_append.mpr ⟨sliced_apart cut (by simp [Ordered]),rest.apart,?_⟩⟩
    · intro q h
      exact (List.mem_append.mp h).elim (each q) (rest.shape q)
    · intro q h
      rcases List.mem_append.mp h with a | b
      · exact ⟨c,List.mem_cons_self,within q a⟩
      · obtain ⟨d,hd,inside⟩ := rest.inside _ b
        exact ⟨d,List.mem_cons_of_mem _ hd,inside⟩
    · intro a ha b hb
      obtain ⟨d,hd,inside⟩ := rest.inside _ hb
      exact ((front d hd).mono_left (within a ha)).mono_right inside

theorem choosePool {p : Profile n} {i price cells ps} (pool : OfferPool p i price cells ps)
    (many : n ≤ ps.length) :
    Supplied p i (labels ps) price ∧ ∀ k, ∃ c ∈ cells, area (labels ps k) ⊆ area [c] := by
  have idx (k : Fin n) : k.val < ps.length := k.isLt.trans_le many
  have elem (k : Fin n) : labels ps k = ps[k.val]'(idx k) := by simp [labels,List.getElem?_eq_getElem (idx k)]
  have member (k) : labels ps k ∈ ps := elem k ▸ List.getElem_mem (idx k)
  refine ⟨⟨fun k => (pool.shape _ (member k)).1,fun k => (pool.shape _ (member k)).2.1,?_,
    fun k => (pool.shape _ (member k)).2.2⟩,fun k => pool.inside _ (member k)⟩
  intro l k distinct
  rw [elem l,elem k]
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact List.pairwise_iff_getElem.mp pool.apart _ _ (idx l) (idx k) lt
  · exact (List.pairwise_iff_getElem.mp pool.apart _ _ (idx k) (idx l) gt).symm

end AzizMackenzie.ConnectedCuts

