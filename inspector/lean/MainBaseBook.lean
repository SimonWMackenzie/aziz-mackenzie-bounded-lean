import MainSnapshots

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks Set MeasureTheory ResidueLift Main

def rowArea {n N} (base : Bases N n) (j : Fin N) := ⋃ i, area (base j i)
def span {n N} (base : Bases N n) (ids : List (Fin N)) := ⋃ j ∈ ids, rowArea base j

noncomputable def book {n N} (base : Bases N n) (ids : List (Fin N)) : Allocation n :=
  fun i => ids.flatMap (fun j => asCells (base j i))

theorem book_cons {n N} (base : Bases N n) (j : Fin N) (js : List (Fin N)) :
    book base (j::js) = join (tableHoldings (base j)) (book base js) := by
  funext i; simp [book,join,tableHoldings]

theorem span_cons {n N} (base : Bases N n) (j : Fin N) (js : List (Fin N)) :
    span base (j::js) = rowArea base j ∪ span base js := by simp [span]

theorem BaseFacts.row_disjoint {n N} {v : Profile n} {base : Bases N n} {U} (f : BaseFacts v base U)
    {j k : Fin N} (ne : j≠k) : Disjoint (rowArea base j) (rowArea base k) := by
  apply disjoint_iUnion_left.mpr
  intro i
  apply disjoint_iUnion_right.mpr
  exact fun l => f.apart j i k l (fun eq => ne (congrArg Prod.fst eq))

theorem BaseFacts.span_disjoint {n N} {v : Profile n} {base : Bases N n} {U} (f : BaseFacts v base U)
    {ids others : List (Fin N)} (no : ∀ j ∈ ids, j∉others) : Disjoint (span base ids) (span base others) := by
  apply disjoint_iUnion_left.mpr; intro j; apply disjoint_iUnion_left.mpr; intro hj
  apply disjoint_iUnion_right.mpr; intro k; apply disjoint_iUnion_right.mpr; intro hk
  exact BaseFacts.row_disjoint f (fun eq => no _ hj (eq ▸ hk))

theorem BaseFacts.book_ok {n N} {v : Profile n} {base : Bases N n} {U} (f : BaseFacts v base U)
    (ids : List (Fin N)) (unique : ids.Nodup) :
    Division (span base ids) (holdings (book base ids)) ∧ EnvyFree v.μ (holdings (book base ids)) := by
  induction ids with
  | nil =>
    refine ⟨⟨fun _ => MeasurableSet.empty,fun _ _ _ => empty_disjoint _,?_⟩,fun _ _ => le_rfl⟩
    simp [span,holdings,book,piece]
  | cons j js ih =>
    obtain ⟨tail,envy⟩ := ih (List.nodup_cons.mp unique).2
    have equals (i : Fin n) : holdings (tableHoldings (base j)) i = area (base j i) :=
      physical_region v _ ⟨f.valid j i,f.ordered j i⟩
    have d : Division (rowArea base j) (holdings (tableHoldings (base j))) := by
      rw [funext equals]
      exact ⟨fun i => area_meas _,fun i k ne => f.apart j i j k (fun same => ne (congrArg Prod.snd same)),rfl⟩
    have fair : EnvyFree v.μ (holdings (tableHoldings (base j))) := by
      intro i k
      rw [equals,equals,←value_area v i _ (f.valid j k) (f.ordered j k),
        ←value_area v i _ (f.valid j i) (f.ordered j i)]
      exact f.envy _ _ _
    have sep : Disjoint (rowArea base j) (span base js) := by
      apply disjoint_iUnion_right.mpr; intro k; apply disjoint_iUnion_right.mpr; intro hk
      exact BaseFacts.row_disjoint f (fun eq => (List.nodup_cons.mp unique).1 (eq ▸ hk))
    rw [book_cons,span_cons]
    exact join_fair v _ _ d tail sep fair envy

def kept {N} (work : Finset (Fin N)) := (List.finRange N).filter (fun j => decide (j∈work))
def outside {N} (work : Finset (Fin N)) := (List.finRange N).filter (fun j => decide (j∉work))

@[simp] theorem mem_kept {N} (work : Finset (Fin N)) (j) : j ∈ kept work ↔ j∈work := by simp [kept]
@[simp] theorem mem_outside {N} (work : Finset (Fin N)) (j) : j ∈ outside work ↔ j∉work := by simp [outside]

theorem span_univ {n N} (base : Bases N n) (s : Finset (Fin N)) :
    span base (List.finRange N) = span base (outside s) ∪ span base (kept s) := by
  ext z
  simp only [span,mem_iUnion,List.mem_finRange,exists_prop,true_and,mem_union,mem_outside,mem_kept]
  constructor
  · rintro ⟨j,h⟩
    by_cases hj : j ∈ s
    · exact Or.inr ⟨j,hj,h⟩
    · exact Or.inl ⟨j,hj,h⟩
  · rintro (⟨j,_,h⟩|⟨j,_,h⟩) <;> exact ⟨j,h⟩

end AzizMackenzie.MainSchedule