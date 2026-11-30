import MainSnapshots

namespace AzizMackenzie.MainSchedule
open Target Physical ResidueLift Main MeasuredExits ExtractionMarks Set MeasureTheory

def permanentBank {n} (x : Frame n) := ⋃ i, holdings x.permanent i

theorem Archive.permanent_sub {n} {v : Profile n} {sealed x} (h : Archive v sealed x) :
    permanentBank x ⊆ bank x.toState := by
  intro z hz
  obtain ⟨i,mem⟩ := mem_iUnion.mp hz
  apply mem_iUnion.mpr ⟨i,?_⟩
  change z ∈ piece (x.cake i)
  rw [h.breakdown i,cells_append]
  exact Or.inr mem

structure PermanentFacts {n} (v : Profile n) (sealed : State n) (x : Frame n) : Prop where
  division : Division (permanentBank x) (holdings x.permanent)
  envy : EnvyFree v.μ (holdings x.permanent)
  apart : Disjoint (bank sealed) (permanentBank x)

theorem Archive.permanent_ok {n} {v : Profile n} {sealed x} (h : Archive v sealed x) :
    PermanentFacts v sealed x := by
  induction h with
  | initial =>
    have empty : permanentBank (Frame.seal sealed) = ∅ := by simp [permanentBank,Frame.seal,Frame.permanent,holdings,piece]
    refine ⟨⟨fun i => MeasurableSet.empty,fun i j _ => empty_disjoint _,rfl⟩,fun i j => le_rfl,?_⟩
    rw [empty]; exact disjoint_empty _
  | replace old R ih => exact ⟨ih.division,ih.envy,ih.apart⟩
  | @pay x i out h call apart ih =>
    let A := ⋃ k, area (out.assigned k)
    have whereAward (k : Fin _) : holdings (tableHoldings out.assigned) k = area (out.assigned k) :=
      physical_region v _ (call.share k)
    have d : Division A (holdings (tableHoldings out.assigned)) := (funext whereAward) ▸ call.partition
    have fair : EnvyFree v.μ (holdings (tableHoldings out.assigned)) := by
      intro i j
      rw [whereAward,whereAward,←value_area v i _ (call.share j).valid (call.share j).ordered,
        ←value_area v i _ (call.share i).valid (call.share i).ordered]
      exact call.envy _ _
    have perm : (x.coreStep out).permanent = join x.permanent (tableHoldings out.assigned) :=
      funext (permanent_add x out)
    have sep : Disjoint (permanentBank x) A := apart.mono_left h.permanent_sub
    obtain ⟨div,envy⟩ := join_fair v _ _ ih.division d sep ih.envy fair
    have after : permanentBank (x.coreStep out) = permanentBank x ∪ A := by
      change (⋃ k, holdings (x.coreStep out).permanent k) = _
      rw [perm,div.covers]
    refine ⟨?_,perm.symm ▸ envy,?_⟩
    · rw [after,perm]; exact div
    · rw [after]; exact disjoint_union_right.mpr ⟨ih.apart,apart.mono_left h.sealed_sub⟩

end AzizMackenzie.MainSchedule