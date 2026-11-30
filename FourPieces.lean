import ResidueGrid

/-! Physical geometry of a full four-agent Core snapshot. Grid cells may
be disconnected. Recutting each nominal label at its own runner-up mark
retains the physical order of every returned residue component. -/
namespace AzizMackenzie.FourPieces
open IntervalLists
abbrev A := Fin 4
abbrev Table := List (Physical.Cell 4)
abbrev Block := List Interval

def gridCells (ls : List Table) : Block := ls.flatMap fun l => l.map Physical.Cell.ends

private theorem chain_lower {V : A → Physical.Valuation} {i : A} {t : ℝ} {xs : Table}
    {ls : List Table} (chain : ResidueGrid.Chain V i t xs ls) (z : ℝ)
    (bound : ∀ e ∈ xs.map Physical.Cell.ends, z ≤ e.1) :
    ∀ e ∈ gridCells ls, z ≤ e.1 := by
  induction chain with
  | last xs val mass => simpa [gridCells] using bound
  | @more xs r later cut tail ih =>
    have both := cut.partition.lowerBound z bound
    intro e he
    change e ∈ r.left.map Physical.Cell.ends ++ gridCells later at he
    rcases List.mem_append.mp he with left|right
    · exact both e (List.mem_append_left _ left)
    · exact ih (fun f hf => both f (List.mem_append_right _ hf)) e right

theorem ordered_grid {V : A → Physical.Valuation} {i : A} {t : ℝ} {xs : Table}
    {ls : List Table} (chain : ResidueGrid.Chain V i t xs ls)
    (ord : Ordered (xs.map Physical.Cell.ends)) : Ordered (gridCells ls) := by
  induction chain with
  | last xs val mass => simpa [gridCells] using ord
  | @more xs r later cut tail ih =>
    have parts := List.pairwise_append.mp (cut.partition.ordered ord)
    apply List.pairwise_append.mpr
    refine ⟨parts.1,ih parts.2.1,?_⟩
    intro c hc
    exact chain_lower tail c.2 (parts.2.2 c hc)

private theorem upper {xs l r : Block} (h : Partition xs l r) (z : ℝ)
    (bound : ∀ e ∈ xs, e.2 ≤ z) : ∀ e ∈ l ++ r, e.2 ≤ z := by
  induction h with
  | start => exact bound
  | @pass c cs l r h ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|rest
    · exact bound _ (by simp)
    · exact ih (fun d hd => bound d (List.mem_cons_of_mem _ hd)) e rest
  | inside a x b xs ax xb =>
    intro d hd
    change d ∈ (a,x)::(x,b)::xs at hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl|rfl|rest
    · exact xb.trans (bound (a,b) (by simp))
    · exact bound (a,b) (by simp)
    · exact bound _ (List.mem_cons_of_mem _ rest)

def retained (parts : List (Block × Block)) : Block := parts.flatMap Prod.fst
def allCells (parts : List (Block × Block)) : Block := parts.flatMap fun q => q.1 ++ q.2

private theorem refined_lower {old : List Block} {parts : List (Block × Block)}
    (cuts : List.Forall₂ (fun a b => Partition a b.1 b.2) old parts)
    (z : ℝ) (bound : ∀ e ∈ old.flatten, z ≤ e.1) : ∀ e ∈ allCells parts, z ≤ e.1 := by
  induction cuts with
  | nil => simp [allCells]
  | @cons x p xs ps h tail ih =>
    intro d hd
    change d ∈ (p.1 ++ p.2) ++ allCells ps at hd
    rcases List.mem_append.mp hd with first|rest
    · exact h.lowerBound z (fun c hc => bound c (List.mem_append_left _ hc)) d first
    · exact ih (fun c hc => bound c (List.mem_append_right _ hc)) d rest

/-- A separate cut in each grid label leaves all cells in physical order,
even when some labels are empty. -/
theorem refined_ordered {old : List Block} {parts : List (Block × Block)}
    (cuts : List.Forall₂ (fun a b => Partition a b.1 b.2) old parts)
    (ord : Ordered old.flatten) : Ordered (allCells parts) := by
  induction cuts with
  | nil => simp [allCells,Ordered]
  | @cons x p xs ps h tail ih =>
    have before := List.pairwise_append.mp (show Ordered (x ++ xs.flatten) from ord)
    apply List.pairwise_append.mpr
    refine ⟨h.ordered before.1,ih before.2.1,?_⟩
    intro a ha
    apply refined_lower tail
    intro b hb
    exact upper h b.1 (fun c hc => before.2.2 c hc b hb) a ha

private theorem retained_sublist (parts : List (Block × Block)) :
    (retained parts).Sublist (allCells parts) := by
  induction parts with
  | nil => exact .slnil
  | cons q tail ih =>
    exact List.Sublist.append (List.sublist_append_left _ _) ih

/-- Concatenate the unawarded prefixes in original label order for the
next Core, with all componentwise masses still in their original cells. -/
theorem residue_ordered {old : List Block} {parts : List (Block × Block)}
    (cuts : List.Forall₂ (fun a b => Partition a b.1 b.2) old parts)
    (ord : Ordered old.flatten) : Ordered (retained parts) :=
  (refined_ordered cuts ord).sublist (retained_sublist parts)
end AzizMackenzie.FourPieces

