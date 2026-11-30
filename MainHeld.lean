import MainRounds
import ExtractionRestore
import GoLeftTables

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks Set MeasureTheory

noncomputable def reunite {n} (E R : Table n) := PoolTables.normalize (E++R)

theorem reunite_region {n} (E R : Table n) : area (reunite E R) = area E ∪ area R := by
  rw [reunite,PoolTables.geometry,GoLeftPhysical.Tables.area_append]

theorem reunite_checked {n} {v : Profile n} {E R : Table n} (e : MeasuredExits.Checked v E)
    (r : MeasuredExits.Checked v R) (apart : Disjoint (area E) (area R)) :
    MeasuredExits.Checked v (reunite E R) := by
  constructor
  · apply PoolTables.valid
    intro c hc
    exact (List.mem_append.mp hc).elim (e.valid c) (r.valid c)
  · have ord := joined_order [E,R] (by simpa using apart) (by
        intro t m
        rcases List.mem_cons.mp m with h|h
        · exact h ▸ e.ordered
        · obtain rfl := List.mem_singleton.mp h
          exact r.ordered)
    simpa [reunite] using ord

theorem reunite_value {n} (v : Profile n) {E R : Table n} (e : MeasuredExits.Checked v E)
    (r : MeasuredExits.Checked v R) (apart : Disjoint (area E) (area R)) (i : Fin n) :
    amount i (reunite E R) = amount i E + amount i R := by
  letI := v.finite i
  have valid := reunite_checked e r apart
  rw [value_area v i _ valid.valid valid.ordered,reunite_region,
    measureReal_union apart (area_meas _),value_area v i _ e.valid e.ordered,value_area v i _ r.valid r.ordered]

structure Held {n} (W : Set ℝ) (E : Table n) (V : Set ℝ) : Prop where
  apart : Disjoint (area E) V
  covers : V ∪ area E = W

theorem pause {n} (v : Profile n) {W : Set ℝ} (x : Frame n) (g : Good v W x.toState)
    {E R : Table n} (r : MeasuredExits.Checked v R) (sep : Disjoint (area E) (area R))
    (cov : area E ∪ area R = area x.remaining) :
    Good v (bank x.toState ∪ area R) (x.replace R).toState ∧
    Held W E (bank x.toState ∪ area R) := by
  have old := g.apart
  rw [←cov,disjoint_union_right] at old
  refine ⟨⟨r,g.division,old.2,rfl,g.fair,g.cash⟩,disjoint_union_right.mpr ⟨old.1.symm,sep⟩,?_⟩
  rw [union_assoc,union_comm (area R),cov,g.cover]

theorem Held.parts {n} {v : Profile n} {W V} {E : Table n} (held : Held W E V)
    (x : Frame n) (gx : Good v V x.toState) :
    Disjoint (area E) (area x.remaining) ∧ Disjoint (bank x.toState) (area E ∪ area x.remaining) ∧
      bank x.toState ∪ (area E ∪ area x.remaining) = W := by
  have dis := held.apart
  rw [←gx.cover,disjoint_union_right] at dis
  refine ⟨dis.2,disjoint_union_right.mpr ⟨dis.1.symm,gx.apart⟩,?_⟩
  rw [union_comm (area E),←union_assoc,gx.cover,held.covers]

theorem Held.close {n} {v : Profile n} {W V} {E : Table n} (held : Held W E V)
    (e : MeasuredExits.Checked v E) (x : Frame n) (gx : Good v V x.toState) :
    Good v W (x.replace (reunite E x.remaining)).toState := by
  obtain ⟨sep,old,cov⟩ := held.parts x gx
  refine ⟨reunite_checked e gx.rest sep,gx.division,?_,?_,gx.fair,gx.cash⟩
  · simpa only [Frame.replace,reunite_region] using old
  · simpa only [Frame.replace,reunite_region] using cov

end AzizMackenzie.MainSchedule