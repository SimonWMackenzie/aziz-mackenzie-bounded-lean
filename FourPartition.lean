import FourInventory
import Main

/-! The physical division attached to a completed Core call and the
ordered cached residue fed into its successor. -/
namespace AzizMackenzie.FourPartition
open Target FourSnapshot FourRoundQueries FourSelect FourInventory FourSets Main Set MeasureTheory
abbrev A := Fin 4
abbrev Table := FourMarks.Table

def used (x : Data) : Set ℝ := ⋃ a : A, points (x.cut a).right

theorem partition (P : Profile 4) (x : Data) (h : x.Realized P) (xs : Table)
    (ord : IntervalLists.Ordered (ends xs)) (len : x.grid.length = 4)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (x.role 3)
      (Physical.amount (x.role 3) xs/4) xs x.grid) :
    Division (used x) (fun i => points (physicalAward x i)) ∧
    Disjoint (used x) (points (residue x)) ∧ used x ∪ points (residue x) = points xs := by
  obtain ⟨cover,apart⟩ := grid_disjoint chain ord
  have bnd (a : A) : a.val < x.grid.length := by rw [len]; exact a.isLt
  have before (a b : A) (lt : a < b) :
      Disjoint (points (block x.grid a)) (points (block x.grid b)) := by
    simpa [block,bnd] using List.pairwise_iff_getElem.mp apart a.val b.val (bnd a) (bnd b) lt
  have sep (a b : A) (ne : a ≠ b) :
      Disjoint (points (block x.grid a)) (points (block x.grid b)) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact before a b lt
    · exact (before b a gt).symm
  have split (a : A) :
      points (x.cut a).left ∪ points (x.cut a).right = points (block x.grid a) ∧
        Disjoint (points (x.cut a).left) (points (x.cut a).right) := by
    obtain ⟨_,_,c⟩ := cut_ok P x h a
    exact ⟨split_cover c.partition, split_disjoint c.partition (h.grid_ok a).2⟩
  have rightIn (a : A) : points (x.cut a).right ⊆ points (block x.grid a) := by
    rw [←(split a).1]; exact subset_union_right
  have leftIn (a : A) : points (x.cut a).left ⊆ points (block x.grid a) := by
    rw [←(split a).1]; exact subset_union_left
  have bij := original_bij P x h
  constructor
  · refine ⟨fun i => measurable _,?_,?_⟩
    · intro i j ne
      exact (sep _ _ (fun z => ne (bij.1 z))).mono (rightIn _) (rightIn _)
    · ext y
      simp only [used,Set.mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨original x i,hi⟩
      · rintro ⟨a,ha⟩
        obtain ⟨i,e⟩ := bij.2 a
        refine ⟨i,?_⟩
        change y ∈ points (x.cut (original x i)).right
        simpa only [e] using ha
  constructor
  · apply Set.disjoint_left.mpr
    intro y hu hr
    rw [residue_set] at hr
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
    obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hr
    by_cases eq : a = b
    · subst b
      exact Set.disjoint_left.mp (split a).2 hb ha
    · exact Set.disjoint_left.mp (sep _ _ eq) (rightIn a ha) (leftIn b hb)
  · rw [residue_set,←cover,←grids x len]
    ext y
    simp only [used,Set.mem_union,Set.mem_iUnion]
    constructor
    · rintro (⟨a,ha⟩|⟨a,ha⟩)
      · exact ⟨a,rightIn a ha⟩
      · exact ⟨a,leftIn a ha⟩
    · rintro ⟨a,ha⟩
      rw [←(split a).1] at ha
      rcases ha with ha|ha
      · exact Or.inr ⟨a,ha⟩
      · exact Or.inl ⟨a,ha⟩

/-- All the physical postconditions of one successful query call, including
the ordering required for its successor. -/
theorem run_ok {k : ℕ} (P : Profile 4) (role : Equiv.Perm A) (tie : Fin 3 → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm (Fin 3)) (xs : Table)
    (valid : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (ord : IntervalLists.Ordered (ends xs))
    (next : Data → (A → Table) → Table → Program 4 k)
    (post : ∀ (x : Data), x.Realized P → FourDecision.Good x.v (kind x.shape) (watched x)
      (allocate x) → Physical.TableValid (PhysicalTarget.profileVal P) (residue x) →
      IntervalLists.Ordered (ends (residue x)) →
      Division (used x) (fun i => points (physicalAward x i)) →
      Disjoint (used x) (points (residue x)) → used x ∪ points (residue x) = points xs →
      EnvyFree P.μ (fun i => points (physicalAward x i)) →
      Verified P (next x (physicalAward x) (residue x))) :
    Verified P (FourSelect.run role tie order xs next) := by
  apply FourRoundQueries.run_ok P role tie xs valid ord
  intro ls s rs len chain shape seen
  let x : Data := ⟨role,tie,order,ls,s,rs⟩
  have h := Data.from_grid P x xs ord len chain shape seen
  obtain ⟨houses,apart,cover⟩ := partition P x h xs ord len chain
  exact post x h (allocation_ok P x h) (residue_valid P x h)
    (residue_sorted P x h xs ord len chain) houses apart cover (fair_sets P x h)
end AzizMackenzie.FourPartition

