import CoreBounded
import ConnectedCuts

namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks SubCoreMachine
variable {n b : ℕ}

structure Supplied (p : Profile n) (i : Fin n) (t : Fin n → Table n) (price : ℝ) : Prop where
  valid : ∀ k, TableValid (profileVal p) (t k)
  one : ∀ k, (t k).length ≤ 1
  separate : ∀ j k, j ≠ k → Disjoint (area (t j)) (area (t k))
  equal : ∀ k, amount i (t k) = price

structure Returned (p : Profile n) (i : Fin n) (t : Fin n → Table n) (price : ℝ)
    (shares : Fin n → Table n) : Prop where
  valid : ∀ k, TableValid (profileVal p) (shares k)
  one : ∀ k, (shares k).length ≤ 1
  within : ∀ j, ∃ k, area (shares j) ⊆ area (t k)
  separate : ∀ j k, j ≠ k → Disjoint (area (shares j)) (area (shares k))
  cutter : amount i (shares i) = price
  envy : ∀ j k, amount j (shares k) ≤ amount j (shares j)

theorem order_of_one (t : Table n) (h : t.length ≤ 1) : Ordered (t.map Cell.ends) := by
  cases t with
  | nil => exact .nil
  | cons c t =>
    cases t with
    | nil => simp [Ordered]
    | cons => simp at h

theorem decoded_supplied (p : Profile n) (i : Fin n) (t : Fin n → Table n) (price : ℝ)
    (offer : Supplied p i t price) (r : SubCoreMachine.Reply n)
    (out : Progress p t ⟨0,RootMeasured.initial t⟩ (rootRequest i) (rootRequest i).agents r) :
    ∃ y, decode i t r = some y ∧ Returned p i t price y.assigned := by
  obtain ⟨a⟩ := assign_exists i t r out.good out.roster
  have cutter : a.result.assigned i = t a.spare := by simp [Assignment.result,assignedTable]
  have ord (k) := order_of_one (t k) (offer.one k)
  have parts (j : Fin n) (hj : j ≠ i) := materialize_ok p t r.world (a.choose j hj).label
    (a.choose j hj).record (out.good.named _ (a.mem j hj)) out.config.valid (offer.valid _) (ord _)
  have within (j : Fin n) : area (a.result.assigned j) ⊆ area (t (a.key j)) := by
    by_cases h : j = i
    · subst j
      rw [a.takeCutter,cutter]
    · rw [(a.picked out.good j h).2,a.named j h]
      exact (show area (t (a.choose j h).label) = _ ∪ _ from
        CoreGridGeometry.partition_area (parts j h).partition) ▸ Set.subset_union_right
  have cash (j k : Fin n) (hk : k ≠ i) :
      amount j (a.result.assigned k) = (ofLex (r.world.records.score j (a.choose k hk).record)).1 := by
    rw [(a.picked out.good k hk).2]
    exact hand_amount out.good out.config offer.valid ord _ (a.mem k hk) j
  refine ⟨a.result,a.decoded,?_,?_,fun j => ⟨_,within j⟩,?_,cutter ▸ offer.equal _,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      rw [cutter]
      exact offer.valid _
    · rw [(a.picked out.good j h).2]
      exact (parts j h).rightValid
  · intro j
    by_cases h : j = i
    · subst j
      rw [cutter]
      exact offer.one _
    · rw [(a.picked out.good j h).2]
      have bound := (pieceCounts (parts j h).partition).2
      simp only [List.length_map] at bound
      exact bound.trans (offer.one _)
  · intro j k ne
    exact ((offer.separate _ _ (fun e => ne (a.key.injective e))).mono_left (within j)).mono_right (within k)
  · intro j k
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · simp [hk]
      · rw [cutter,cash _ k hk,offer.equal a.spare,←offer.equal (a.choose k hk).label,
          whole_amount out.changes out.config offer.valid ord]
        exact Prod.Lex.monotone_fst _ _ (out.good.inside _ (a.mem k hk) i)
    · rw [cash j j hj]
      by_cases hk : k = i
      · subst k
        rw [cutter,whole_amount out.changes out.config offer.valid ord]
        have le := out.good.free _ (a.mem j hj) a.spare (by simp [rootRequest]) a.vacant
        rw [a.owner] at le
        exact Prod.Lex.monotone_fst _ _ le
      · rw [cash j k hk]
        have le := out.good.envy _ (a.mem j hj) _ (a.mem k hk)
        rw [a.owner] at le
        exact Prod.Lex.monotone_fst _ _ le

noncomputable def present (i : Fin n) (t : Fin n → Table n)
    (bad : Program n b) (next : (Fin n → Table n) → Program n b) :=
  compile t (fun _ => bad) (fun r => match decode i t r with
    | none => bad
    | some z => next z.assigned) (passes n (n-1)) (run (n-1) ⟨0,RootMeasured.initial t⟩ (rootRequest i))

theorem present_ok (p : Profile n) (two : 2 ≤ n) (i : Fin n) (t : Fin n → Table n) (price : ℝ)
    (off : Supplied p i t price) (bad : Program n b) (next : (Fin n → Table n) → Program n b)
    (post : ∀ z, Returned p i t price z → Verified p (next z)) : Verified p (present i t bad next) := by
  have ord (k) := order_of_one (t k) (off.one k)
  let f := rootRequest i
  have ncrew : f.agents.length < (List.finRange n).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨i,by simp,by simp⟩
  have limit : f.agents.length < n := by simpa using ncrew
  have labs : f.labels.length = n := by simp [f,rootRequest]
  have depth : n-2+1 = n-1 := by omega
  let w : World n := ⟨0,RootMeasured.initial t⟩
  have execution := tight_depth p t (n-2) w f (by omega) (by omega) ((List.nodup_finRange n).filter _)
    (List.nodup_finRange n) (initial_configuration p i t off.valid ord) (root_feasible w i)
  rw [depth] at execution
  apply compile_ok p t off.valid ord _ _ _ (run_bounded _ _ _ (root_small i)) execution
  intro r h
  obtain ⟨y,hy,hy'⟩ := decoded_supplied p i t price off r h
  change Verified p (match decode i t r with | none => bad | some z => next z.assigned)
  rw [hy]
  exact post _ hy'

end AzizMackenzie.ConnectedCuts

