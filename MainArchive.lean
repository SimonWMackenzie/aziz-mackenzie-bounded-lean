import MainRounds
import ExtractionSnapshots

namespace AzizMackenzie.MainSchedule
open Target Physical ResidueLift Main MeasuredExits ExtractionMarks Set MeasureTheory

/-- Each post-snapshot Core award is appended to the physical permanent pot.
Holding a disputed strip aside changes the residue only. -/
inductive Archive {n} (v : Profile n) (sealed : State n) : Frame n → Prop where
  | initial : Archive v sealed (Frame.seal sealed)
  | pay {x : Frame n} {i : Fin n} {out : Answer n} (prior : Archive v sealed x)
      (call : Local v i x.remaining out)
      (apart : Disjoint (bank x.toState) (⋃ k, area (out.assigned k))) :
      Archive v sealed (x.coreStep out)
  | replace {x : Frame n} (old : Archive v sealed x) (R : Table n) : Archive v sealed (x.replace R)

theorem Steps.good {n} {v : Profile n} {W} {xs : List (Fin n)} {x y : Frame n}
    (cs : Steps v xs x y) (before : Good v W x.toState) : Good v W y.toState := by
  induction cs with
  | nil => exact before
  | cons call rest ih => exact ih (good_add v before call)

theorem Archive.steps {n} {v : Profile n} {sealed : State n} {W} {xs : List (Fin n)}
    {x y : Frame n} (cs : Steps v xs x y) (old : Archive v sealed x) (g : Good v W x.toState) :
    Archive v sealed y := by
  induction cs with
  | nil => exact old
  | cons call rest ih =>
    exact ih (.pay old call (g.apart.mono_right (call.cover ▸ subset_union_left))) (good_add v g call)

theorem Archive.follows {n} {v : Profile n} {sealed : State n} {W} {x y : Frame n}
    (old : Archive v sealed x) (g : Good v W x.toState) (p : Trail v x y) : Archive v sealed y := by
  obtain ⟨_,cs⟩ := p
  exact Archive.steps cs old g

theorem Archive.breakdown {n} {v : Profile n} {sealed} {x : Frame n} (h : Archive v sealed x) :
    ∀ i, x.cake i = sealed.cake i ++ x.permanent i := by
  induction h with
  | initial => intro i; change sealed.cake i = sealed.cake i ++ []; simp
  | @pay x i out h call apart ih =>
    intro j
    change x.cake j ++ asCells (out.assigned j) = _
    rw [permanent_add,←List.append_assoc,←ih]
  | replace old R ih => exact ih

theorem Archive.bonus {n} {v : Profile n} {sealed} {x : Frame n} (h : Archive v sealed x) :
    ∀ i j, x.cash i j = sealed.cash i j + ((x.later.map fun row => amount i (row j)).sum) := by
  induction h with
  | initial => intro i j; simp [Frame.seal]
  | @pay x i out h call apart ih =>
    intro i j
    change x.cash i j + amount i (out.assigned j) = _
    simp [Frame.coreStep,ih i j]
    ring
  | replace old R ih => exact ih

end AzizMackenzie.MainSchedule