import FourSets
import Main

/-! Convert the four physical holdings into the literal endpoint conventions
of the Robertson–Webb theorem. Half-open cells cover (0,1]; give point 0
to agent 0, preserving four atomless value functions exactly. -/
namespace AzizMackenzie.FourLeaf
open Set MeasureTheory Target Main FourSets
abbrev A := Fin 4
abbrev Table := List (Physical.Cell 4)

noncomputable def endpoint (z : ℝ) : Point := if h : z ∈ Physical.UnitCake then ⟨z,h⟩ else start
noncomputable def outputCells (xs : Table) : List Target.Cell :=
  xs.map (fun c => .openLeft (endpoint c.ends.1) (endpoint c.ends.2))

theorem denote (P : Profile 4) (xs : Table)
    (valid : Physical.TableValid (PhysicalTarget.profileVal P) xs) :
    Target.piece (outputCells xs) = points xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hc := valid c (by simp)
    have tail := ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    change Ioc (endpoint c.ends.1).val (endpoint c.ends.2).val ∪ Target.piece (outputCells cs) =
      Ioc c.ends.1 c.ends.2 ∪ points cs
    simp [endpoint,hc.left,hc.right,tail]

noncomputable def terminal (a : A → Table) : Allocation 4 := fun i =>
  if i=0 then Target.Cell.closed start start :: outputCells (a i) else outputCells (a i)

theorem denotation (P : Profile 4) (a : A → Table)
    (val : ∀ i, Physical.TableValid (PhysicalTarget.profileVal P) (a i)) (i : A) :
    Target.piece (terminal a i) = (if i=0 then ({0} : Set ℝ) else ∅) ∪ points (a i) := by
  by_cases h : i=0
  · simp [terminal,h,Target.piece,Target.Cell.points,start,denote P _ (val _)]
  · simp [terminal,h,denote P _ (val _)]

theorem finish (P : Profile 4) (a : A → Table)
    (val : ∀ i, Physical.TableValid (PhysicalTarget.profileVal P) (a i))
    (division : Division (Ioc (0:ℝ) 1) (fun i => points (a i)))
    (fair : EnvyFree P.μ (fun i => points (a i))) :
    IsAllocation P.μ (terminal a) := by
  have mem (i : A) (x : ℝ) : x ∈ Target.piece (terminal a i) ↔
      (i = 0 ∧ x = 0) ∨ x ∈ points (a i) := by
    rw [denotation P _ val]
    by_cases h : i=0 <;> simp [h]
  have mass (i j : A) : (P.μ i).real (Target.piece (terminal a j)) = (P.μ i).real (points (a j)) := by
    letI := P.atomless i
    rw [denotation P _ val]
    by_cases h : j=0
    · simp only [h,if_true,singleton_union]
      exact measureReal_congr (insert_ae_eq_self _ _)
    · simp [h]
  refine ⟨?_,?_,?_⟩
  · ext x
    change (x ∈ ⋃ i, Target.piece (terminal a i)) ↔ x ∈ Icc (0:ℝ) 1
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      rcases (mem i x).mp hi with ⟨_,rfl⟩|h
      · exact ⟨le_rfl,zero_le_one⟩
      · have m := division.within i h
        exact ⟨m.1.le,m.2⟩
    · intro h
      rcases eq_or_lt_of_le h.1 with eq|gt
      · exact ⟨0,(mem 0 x).mpr (Or.inl ⟨rfl,eq.symm⟩)⟩
      · have member : x ∈ Ioc (0:ℝ) 1 := ⟨gt,h.2⟩
        rw [←division.covers] at member
        obtain ⟨i,hi⟩ := mem_iUnion.mp member
        exact ⟨i,(mem _ _).mpr (Or.inr hi)⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases (mem _ _).mp hi with ⟨i0,eq⟩|h
    · rcases (mem _ _).mp hj with ⟨j0,_⟩|h'
      · exact ne (i0.trans j0.symm)
      · exact (division.within j h').1.ne' eq
    · rcases (mem _ _).mp hj with ⟨_,eq⟩|h'
      · exact (division.within i h).1.ne' eq
      · exact Set.disjoint_left.mp (division.disjoint i j ne) h h'
  · intro i j
    simpa only [mass] using fair i j
end AzizMackenzie.FourLeaf

