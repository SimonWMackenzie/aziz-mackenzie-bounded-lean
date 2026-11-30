import GoLeftRun
import GoLeftCustody
namespace AzizMackenzie.GoLeftPhysical
open GoLeftControl Target Physical PhysicalTarget SuffixCut ExtractionMarks Set
variable {n : ℕ} {J : Type*} [DecidableEq J]

namespace Tables

theorem cells_append (xs ys : List Target.Cell) : piece (xs ++ ys) = piece xs ∪ piece ys := by
  induction xs with
  | nil => simp [piece]
  | cons c cs ih => simp only [List.cons_append,piece,ih,union_assoc]

theorem cell_flatMap {A : Type*} (items : List A) (f : A → List Target.Cell) (z : ℝ) :
    z ∈ piece (items.flatMap f) ↔ ∃ a ∈ items, z ∈ piece (f a) := by
  induction items with
  | nil => simp [piece]
  | cons a as ih => simp [cells_append,ih]

theorem area_flatMap {A : Type*} (items : List A) (f : A → Table n) (z : ℝ) :
    z ∈ area (items.flatMap f) ↔ ∃ a ∈ items, z ∈ area (f a) := by
  induction items with
  | nil => simp [area,region]
  | cons a as ih => simp [area_append,ih]

theorem holding_valid (t : Tables J n) {p : Profile n} {s : Snapshots J (Fin n) ℝ}
    (h : Corresponds t s p) (j : J) (k : Fin n) (g : ℕ) :
    TableValid (profileVal p) (t.holding j k g) := by
  have frontValid : TableValid (profileVal p) (t.front j k g) := by
    induction g with
    | zero => simp [front,TableValid]
    | succ g ih =>
      intro c hc
      exact (List.mem_append.mp hc).elim (ih c) (h.strip_valid j k g c)
  intro c hc
  exact (List.mem_append.mp hc).elim (h.base_valid j k c) (frontValid c)

theorem award_geometry (t : Tables J n) {p : Profile n} {s : Snapshots J (Fin n) ℝ}
    (h : Corresponds t s p) (who : Equiv.Perm (Fin n)) (j : J) (i : Fin n) (o : Orders n)
    (same : o.names = s.extractors) :
    piece (asCells (t.holding j (who.symm i) (position o (who.symm i) i))) = award s who.symm i j := by
  rw [cells_area p _ (t.holding_valid h _ _ _),t.held_geometry h,position_eq,same]
  rfl

theorem payout_geometry {q : ℕ} (a : Allocation q) (rank : ℕ) :
    piece (payout a rank) = paidSet (fun i => piece (a i)) rank := by
  by_cases h : rank < q <;> simp [paidSet,payout,h,piece]

theorem freeze_bank (t : Tables J n) {p : Profile n} {s : Snapshots J (Fin n) ℝ}
    (h : Corresponds t s p) (o : Orders n) (same : o.names = s.extractors)
    (d : Fin n → ℕ) (who : Equiv.Perm (Fin n)) (old : Ledger J n)
    (keep removed feeRows : Finset J) (chosen : Option (Fin n)) (pay : Allocation n) (i : Fin n) :
    piece ((t.freeze o d who old keep removed feeRows chosen pay).assigned i) =
      afterDeposit removed (piece (old.assigned i)) (award s who.symm i) (piece (pay i)) := by
  unfold freeze afterDeposit
  rw [cells_append,cells_append]
  congr 2
  ext z
  simp only [cell_flatMap,mem_pool,Finset.mem_toList,t.award_geometry h who _ i o same]

theorem scraps_geometry (t : Tables J n) {p : Profile n} {s : Snapshots J (Fin n) ℝ}
    (h : Corresponds t s p) (o : Orders n) (same : o.names = s.extractors) (d : Fin n → ℕ)
    (who : Equiv.Perm (Fin n)) (feeRows : Finset J) (chosen : Option (Fin n)) (j : J) (k : Fin n) :
    area (t.scraps o d who feeRows chosen j k) =
      s.returned j k (s.rank k (who k)) \
        (if j ∈ feeRows ∧ chosen = some k then s.strip j k (d k) else ∅) := by
  classical
  have rank : position o k (who k) = s.rank k (who k) := by rw [position_eq,same]; rfl
  ext z
  simp only [scraps,area_flatMap,List.mem_filter,List.mem_range,decide_eq_true_eq,h.strip_region,
    same,rank,Snapshots.returned,mem_diff,mem_prefix]
  constructor
  · rintro ⟨g,⟨lt,ge,free⟩,hz⟩
    refine ⟨⟨⟨g,lt,hz⟩,?_⟩,?_⟩
    · rintro ⟨b,hb,old⟩
      exact ((s.strips_disjoint j k) (ne_of_lt (lt_of_lt_of_le hb ge))).notMem_of_mem_left old hz
    · split
      next use =>
        intro paid
        exact ((s.strips_disjoint j k) (fun eq => free ⟨use.1,use.2,eq⟩)).notMem_of_mem_left hz paid
      next => simp
  · rintro ⟨⟨⟨g,lt,hz⟩,noPrefix⟩,noFee⟩
    refine ⟨g,⟨lt,le_of_not_gt (fun before => noPrefix ⟨g,before,hz⟩),?_⟩,hz⟩
    rintro ⟨row,chosen,eq⟩
    rw [if_pos ⟨row,chosen⟩] at noFee
    exact noFee (eq ▸ hz)

end Tables
end AzizMackenzie.GoLeftPhysical

