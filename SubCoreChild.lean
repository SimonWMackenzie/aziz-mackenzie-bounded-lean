import SubCoreLoop

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

structure After (v : Profile n) (tables : Id n → SuffixCut.Table n) (c : ContestData n)
    (w : World n) (won : List (Hand n)) (y : Reply n) : Prop where
  returned : Progress v tables (owners w won) (nested c w won) (nested c w won).agents y
  changes : Changes (fun i k => hasAgent won i = true ∧ k ∈ c.labels) w y.world
  config : Configuration v tables y.world c.parent
  feasible : Feasible y.world c.parent
  prior : Round y.world c.parent c.old c.log
  prices : Prices y.world c.parent c.players c.free c.cash c.first
  observer : ∀ i, hasAgent won i = false → LiveFor y.world c.parent c.log i (c.cash i)
  positive : ∀ i, zeroValue y.world.d < (c.cash i).read y.world.d
  participants : ∀ i, hasAgent won i = true ↔ ∃ h ∈ y.hands, h.agent = i
  member : ∀ h ∈ y.hands, h.agent ∈ c.players
  paid : ∀ h ∈ y.hands, (c.cash h.agent).read y.world.d ≤ y.world.records.score h.agent h.record
  margins : ∀ l, (nested c w won).margin l = cutoff y.world c.parent c.log won l
  size : y.hands.length = won.length

theorem LoopState.after {v : Profile n} {tables c w won y} (st : LoopState v tables c w won)
    (out : Progress v tables (owners w won) (nested c w won) (nested c w won).agents y) :
    After v tables c w won y := by
  have own := (owners_changes w won st.config.separate st.named).widen
    (U:=fun i k => hasAgent won i = true ∧ k ∈ c.labels) (by
      intro i l h
      obtain ⟨q,hq,e⟩ := List.mem_map.mp (occupied_iff.mp h.2)
      exact ⟨h.1,e ▸ st.allowed q hq⟩)
  have g := own.trans (out.changes.widen (by
    intro i k active
    exact ⟨(List.mem_filter.mp active.1).2,active.2⟩))
  have ec := st.config.grow g out.config.valid out.config.separate out.config.ends out.config.zero
  have who := child_roster st.player out.roster
  have participates (q : Hand n) (hq : q ∈ y.hands) :
      ∃ h ∈ won, h.agent = q.agent := by
    have inWin := (who _).mpr ⟨q,hq,rfl⟩
    exact List.mem_map.mp (holder_iff.mp inWin)
  refine ⟨out,g,ec,st.feasible.grow g st.config.valid st.config.marginNames st.config.dims,
    st.old.grow st.config.valid g,st.prices.grow g st.config.dims st.config.marginNames
      (fun _ _ k hk together => (c.elsewhere k hk).2 together.2),
    fun i outside => (st.observer i outside).grow g (fun _ both => by simp [outside] at both)
      (st.prices.born _) st.config.marginNames,?_,who,?_,?_,?_,out.roster.size.trans st.child_size⟩
  · intro i
    have atStart : zeroScalar.read w.d < (c.cash i).read w.d := (zero_read _).trans_lt (st.positive i)
    exact (zero_read y.world.d).symm.trans_lt (g.strict (.scalar zeroScalar) (.scalar (c.cash i))
      (Nat.zero_le _) (st.prices.born _) atStart)
  · intro q hq
    obtain ⟨h,hh,eq⟩ := participates q hq
    exact eq ▸ st.player h hh
  · intro q hq
    obtain ⟨h,hh,eq⟩ := participates q hq
    have oldCash : (nested c w won).benchmark h.agent = ⟨w.d,w.records.score h.agent h.record⟩ := by
      have found := select_unique Hand.agent (List.inj_on_of_nodup_map st.agents) h hh
      simp [nested,childCall,found]
    have born : ((nested c w won).benchmark h.agent).d ≤ w.d := by rw [oldCash]
    have stored : ((nested c w won).benchmark h.agent).read w.d = w.records.score h.agent h.record := by
      rw [oldCash]
      exact Scalar.read_birth _
    have now := g.fixed_le (q:=.scalar (c.cash h.agent)) (t:=.scalar ((nested c w won).benchmark h.agent))
      (st.prices.born _) born trivial trivial ((st.paid h hh).trans_eq stored.symm)
    rw [eq] at now
    exact now.trans (out.good.meets q hq)
  · intro k
    have known (r) (el : Eligible c.log won k r) : r ∈ w.records.chain k := by
      obtain ⟨e,he,lab,hit,_⟩ := el
      exact lab ▸ (st.old.inLog e he _ hit).1
    rw [cutoff,scan_unchanged st.config.valid ec.valid g c.log won k known]
    rfl

end AzizMackenzie.SubCoreMachine
