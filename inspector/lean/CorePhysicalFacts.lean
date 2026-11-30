import CoreAssignment
import CoreDistribution
import SubCoreEntry

namespace AzizMackenzie.SubCoreMachine
open Target Records Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks CoreGridGeometry
variable {n : ℕ}

theorem Assignment.distribution {v : Profile n} {cutter : Id n} {input t r}
    (a : Assignment cutter t r) (grid : Grid v cutter input t)
    (good : Good r.world (rootRequest cutter) r.hands)
    (config : Configuration v t r.world (rootRequest cutter)) :
    Distribution v input a.result.assigned a.result.residue := by
  have pieces (i : Id n) (hi : i ≠ cutter) := materialize_ok v t r.world (a.choose i hi).label
    (a.choose i hi).record (good.named _ (a.mem i hi)) config.valid (grid.valid _) (grid.ordered _)
  apply Distribution.of_splits grid (wasteTable a.spare t r) a.result.assigned a.key
  · intro i
    by_cases hi : i = cutter
    · subst i
      rw [a.cutter_waste,a.takeCutter]
      simpa [Assignment.result,assignedTable] using (Partition.start ((t a.spare).map Cell.ends))
    · obtain ⟨left,right⟩ := a.picked good i hi
      rw [left,right,a.named i hi]
      exact (pieces i hi).partition
  · intro k
    obtain ⟨i,rfl⟩ := a.key.surjective k
    by_cases hi : i = cutter
    · subst i
      rw [a.cutter_waste]
      simp [TableValid]
    · rw [(a.picked good i hi).1]
      exact (pieces i hi).leftValid
  · intro i
    by_cases hi : i = cutter
    · subst i
      simpa [Assignment.result,assignedTable] using grid.valid a.spare
    · rw [(a.picked good i hi).2]
      exact (pieces i hi).rightValid

theorem hand_amount {v : Profile n} {t : Id n → Table n} {r : Reply n} {f : Call n}
    (g : Good r.world f r.hands) (cfg : Configuration v t r.world f)
    (valid : ∀ k, TableValid (profileVal v) (t k)) (ord : ∀ k, Ordered ((t k).map Cell.ends))
    (h : Hand n) (hh : h ∈ r.hands) (i : Id n) :
    amount i (materialize t r.world h.label h.record).2 = (ofLex (r.world.records.score i h.record)).1 := by
  let parts := materialize_ok v t r.world h.label h.record (g.named h hh) cfg.valid (valid _) (ord _)
  have ordered := (List.pairwise_append.mp (parts.partition.ordered (ord _))).2.1
  have cash := (cfg.valid.realizes h.label h.record (g.named h hh) i).symm
  exact (cached_union_value v i _ parts.rightValid ordered).trans
    ((congrArg (v.μ i).real parts.geometry).trans cash)

theorem materialize_whole {t : Id n → Table n} {r : Reply n} {T}
    (past : Changes T ⟨0,RootMeasured.initial t⟩ r.world) (k : Id n) :
    materialize t r.world k (2*k.val) = ([],t k) := by
  have named : 2*k.val ∈ (RootMeasured.initial t).chain k := by
    change 2*k.val ∈ [2*k.val,2*k.val+1]
    simp
  have endpoint : r.world.records.endpoint (2*k.val) = RootMeasured.left (t k) :=
    (past.ends _ _ named).trans (root_whole_endpoint _ _ (fun l (j : Fin n) _ => amount j (t l)) k)
  unfold materialize
  rw [endpoint]
  cases e : t k with
  | nil => rfl
  | cons c cs =>
    have low := (RootMeasured.endpoints_in_hull (c::cs) c List.mem_cons_self).1
    simp [MarkedGeometry.splitAt,low]

theorem whole_amount {v : Profile n} {t : Id n → Table n} {r : Reply n} {cutter : Id n} {T}
    (past : Changes T ⟨0,RootMeasured.initial t⟩ r.world)
    (cfg : Configuration v t r.world (rootRequest cutter))
    (valid : ∀ k, TableValid (profileVal v) (t k)) (ord : ∀ k, Ordered ((t k).map Cell.ends)) (i k : Id n) :
    amount i (t k) = (ofLex (r.world.records.score i (2*k.val))).1 := by
  have h := cfg.valid.realizes k (2*k.val) (cfg.marginNames k) i
  have named : 2*k.val ∈ (RootMeasured.initial t).chain k := by
    change 2*k.val ∈ [2*k.val,2*k.val+1]
    simp
  have endpoint : r.world.records.endpoint (2*k.val) = RootMeasured.left (t k) :=
    (past.ends _ _ named).trans (root_whole_endpoint _ _ (fun l (j : Fin n) _ => amount j (t l)) k)
  change _ = suffix v i (t k) _ at h
  rw [endpoint] at h
  exact (RootMeasured.whole_score v i _ (valid k) (ord k)).trans h.symm

theorem Assignment.fair {v : Profile n} {cutter : Id n} {input t r T}
    (a : Assignment cutter t r) (grid : Grid v cutter input t)
    (g : Good r.world (rootRequest cutter) r.hands)
    (cfg : Configuration v t r.world (rootRequest cutter))
    (past : Changes T ⟨0,RootMeasured.initial t⟩ r.world) :
    ∀ i j, amount i (a.result.assigned j) ≤ amount i (a.result.assigned i) := by
  have cash (i j : Id n) (hj : j ≠ cutter) :
      amount i (a.result.assigned j) = (ofLex (r.world.records.score i (a.choose j hj).record)).1 := by
    rw [(a.picked g j hj).2]
    exact hand_amount g cfg grid.valid grid.ordered _ (a.mem j hj) i
  have cutterTable : a.result.assigned cutter = t a.spare := by simp [Assignment.result,assignedTable]
  intro i j
  by_cases hi : i = cutter
  · subst i
    by_cases hj : j = cutter
    · simp [hj]
    · rw [cutterTable,cash _ j hj,grid.equal a.spare,← grid.equal (a.choose j hj).label,
        whole_amount past cfg grid.valid grid.ordered]
      exact Prod.Lex.monotone_fst _ _ (g.inside _ (a.mem j hj) cutter)
  · rw [cash i i hi]
    by_cases hj : j = cutter
    · subst j
      rw [cutterTable,whole_amount past cfg grid.valid grid.ordered]
      have best := g.free _ (a.mem i hi) a.spare (by simp [rootRequest]) a.vacant
      rw [a.owner] at best
      exact Prod.Lex.monotone_fst _ _ best
    · rw [cash i j hj]
      have best := g.envy _ (a.mem i hi) _ (a.mem j hj)
      rw [a.owner] at best
      exact Prod.Lex.monotone_fst _ _ best

end AzizMackenzie.SubCoreMachine


