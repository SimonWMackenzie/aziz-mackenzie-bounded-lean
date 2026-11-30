import MainArchive

namespace AzizMackenzie.MainSchedule
open Target Physical ResidueLift Main MeasuredExits ExtractionMarks Set MeasureTheory

theorem Local.below {n} {v : Profile n} {i xs out} (h : Local v i xs out) (j : Fin n) :
    area (out.assigned j) ⊆ area xs :=
  h.cover ▸ (subset_iUnion (fun k => area (out.assigned k)) j).trans subset_union_left

theorem Local.leftover {n} {v : Profile n} {i xs out} (h : Local v i xs out) :
    area out.remainder ⊆ area xs := h.cover ▸ subset_union_right

theorem Generated.subset {n} {v : Profile n} {hn first st k base last}
    (g : Generated v hn first st k base last) :
    area last.remaining ⊆ area st.remaining ∧ ∀ j i, area (base j i) ⊆ area st.remaining := by
  induction g with
  | nil s k => exact ⟨subset_rfl,fun j => j.elim0⟩
  | step call later ih =>
    refine ⟨ih.1.trans call.leftover,?_⟩
    intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · exact call.below
    · exact fun i => (ih.2 a i).trans call.leftover

theorem Generated.facts {n} {v : Profile n} {hn first st k base last}
    (g : Generated v hn first st k base last) : BaseFacts v base (area last.remaining) := by
  induction g with
  | nil => exact ⟨fun j => j.elim0,fun j => j.elim0,fun j => j.elim0,fun j => j.elim0,fun j => j.elim0⟩
  | @step first st k a base last call rest ih =>
    have s := rest.subset
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact Fin.cases (fun i => (call.share i).valid) ih.valid
    · exact Fin.cases (fun i => (call.share i).ordered) ih.ordered
    · exact Fin.cases call.envy ih.envy
    · intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · intro i t
        refine Fin.cases ?_ (fun p => ?_) t
        · intro m ne
          exact call.partition.disjoint _ _ (fun same => ne (by simp [same]))
        · intro m _
          exact call.disjoint.mono (subset_iUnion (fun k => area (a.assigned k)) i) (s.2 p m)
      · intro i t
        refine Fin.cases ?_ (fun p => ?_) t
        · intro m _
          exact (call.disjoint.mono (subset_iUnion (fun k => area (a.assigned k)) m) (s.2 l i)).symm
        · intro m ne
          exact ih.apart l i p m (fun eq => ne (congrArg (fun z : Fin k × Fin n => (z.1.succ,z.2)) eq))
    · exact Fin.cases (fun i => call.disjoint.mono (subset_iUnion (fun k => area (a.assigned k)) i) s.1) ih.residue

theorem cells_append (a b : List Target.Cell) : piece (a++b) = piece a ∪ piece b := by
  induction a with
  | nil => simp [piece]
  | cons c t ih => simp [piece,ih,union_assoc]

theorem Archive.sealed_sub {n} {v : Profile n} {sealed x} (h : Archive v sealed x) :
    bank sealed ⊆ bank x.toState := by
  intro z hz
  obtain ⟨i,mem⟩ := Set.mem_iUnion.mp hz
  apply Set.mem_iUnion.mpr ⟨i,?_⟩
  have eq := h.breakdown i
  change z ∈ piece (x.cake i)
  rw [eq]
  rw [cells_append]
  exact Or.inl mem

theorem Archive.residue_sub {n} {v : Profile n} {sealed x W} (h : Archive v sealed x)
    (start : Good v W sealed) (now : Good v W x.toState) : area x.remaining ⊆ area sealed.remaining := by
  intro z hz
  have inside : z∈W := now.cover ▸ Or.inr hz
  rw [←start.cover] at inside
  exact inside.resolve_left (fun mem => now.apart.notMem_of_mem_left (h.sealed_sub mem) hz)

theorem archive_facts {n} {v : Profile n} {hn first st k base last} {W x}
    (g : Generated v hn first st k base last) (firstOK : Good v W last)
    (h : Archive v last x) (valid : Good v W x.toState) : BaseFacts v base (area x.remaining) where
  valid := g.facts.valid
  ordered := g.facts.ordered
  envy := g.facts.envy
  apart := g.facts.apart
  residue := fun j k => (g.facts.residue j k).mono_right (h.residue_sub firstOK valid)

noncomputable def flattenBases {N n} (base : Bases N n) (i : Fin n) : List Target.Cell :=
  (List.finRange N).flatMap (fun j => asCells (base j i))

theorem Generated.awards {n} {v : Profile n} {hn first st k base last}
    (g : Generated v hn first st k base last) (i : Fin n) :
    last.cake i = st.cake i ++ flattenBases base i := by
  induction g with
  | nil => simp [flattenBases]
  | step call rest ih =>
    rw [ih]
    simp only [flattenBases,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      Fin.cons_zero,Fin.cons_succ]
    change (_ ++ _) ++ _ = _ ++ (_ ++ _)
    exact List.append_assoc _ _ _

end AzizMackenzie.MainSchedule