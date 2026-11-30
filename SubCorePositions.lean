import SubCoreFirst

/-! Read a single current record table in the relative rank coordinates
of a caller. Positions are used solely to apply the finite alternating
argument. All stored histories and all executable branches use record IDs. -/
namespace AzizMackenzie.SubCoreMachine
open Records
variable {n : ℕ}

def index (w : World n) (k : Id n) (r : ℕ) : ℕ := (w.records.chain k).idxOf r

theorem index_order {w : World n} {phys} (v : Valid w.records phys) {k r s}
    (hr : r ∈ w.records.chain k) (hs : s ∈ w.records.chain k) (a : Id n) :
    index w k r ≤ index w k s ↔ w.records.score a s ≤ w.records.score a r := by
  have order {u t : ℕ} (hu : u ∈ w.records.chain k) (ht : t ∈ w.records.chain k)
      (before : index w k u < index w k t) : w.records.Before u t := by
    have p := List.pairwise_iff_getElem.mp (v.sorted k) _ _
      (List.idxOf_lt_length_of_mem hu) (List.idxOf_lt_length_of_mem ht) before
    simpa only [List.getElem_idxOf] using p
  constructor
  · intro h
    rcases h.lt_or_eq with hl | he
    · exact (order hr hs hl).2 a |>.le
    · exact ((List.idxOf_inj hr).mp he) ▸ le_rfl
  · intro h
    by_contra! rel
    exact (not_lt_of_ge h) ((order hs hr rel).2 a)

noncomputable def atPosition (w : World n) (base : Id n → ℕ) (a k : Id n) (p : ℕ) : Value w.d :=
  let records := w.records.chain k
  let q := min (index w k (base k)+p) (records.length-1)
  w.records.score a (records[q]?.getD (base k))

def position (w : World n) (base : Id n → ℕ) (k : Id n) (r : ℕ) : ℕ :=
  index w k r - index w k (base k)

theorem read_position {w : World n} (base : Id n → ℕ) {k r}
    (hr : r ∈ w.records.chain k) (after : index w k (base k) ≤ index w k r) (a : Id n) :
    atPosition w base a k (position w base k r) = w.records.score a r := by
  have valid : index w k r < (w.records.chain k).length := List.idxOf_lt_length_of_mem hr
  have within : index w k r ≤ (w.records.chain k).length - 1 := by omega
  simp only [atPosition,position,Nat.add_sub_of_le after,Nat.min_eq_left within]
  rw [show (w.records.chain k)[index w k r]? = some r from List.getElem?_idxOf hr]
  rfl

theorem atPosition_anti {w : World n} {phys} (v : Valid w.records phys)
    (base : Id n → ℕ) (a k : Id n) (mem : base k ∈ w.records.chain k) :
    Antitone (atPosition w base a k) := by
  intro i j le
  let l := w.records.chain k
  have ne : 0 < l.length := List.length_pos_of_mem mem
  let ix := fun p => min (index w k (base k)+p) (l.length-1)
  have bound (p) : ix p < l.length := (Nat.min_le_right _ _).trans_lt (by omega)
  have ord : ix i ≤ ix j := min_le_min_right _ (Nat.add_le_add_left le _)
  change w.records.score a (l[ix j]?.getD _) ≤ w.records.score a (l[ix i]?.getD _)
  rw [List.getElem?_eq_getElem (bound i),List.getElem?_eq_getElem (bound j)]
  rcases ord.lt_or_eq with h | eq
  · exact ((List.pairwise_iff_getElem.mp (v.sorted k) _ _ (bound i) (bound j) h).2 a).le
  · simp [eq]

end AzizMackenzie.SubCoreMachine
