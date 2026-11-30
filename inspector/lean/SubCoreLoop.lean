import SubCoreProgress

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

structure ContestData (n : ℕ) where
  parent : Call n
  old : List (Hand n)
  players : List (Id n)
  labels : List (Id n)
  free : List (Id n)
  log : Log n
  first : List (Hand n)
  cash : Id n → Scalar
  agentUnique : players.Nodup
  labelUnique : labels.Nodup
  count : players.length = labels.length+1
  participants : ∀ i ∈ players, i ∈ parent.agents
  original : ∀ k, k ∈ labels ↔ ∃ x ∈ old, x.label = k
  sublabels : ∀ k ∈ labels, k ∈ parent.labels
  elsewhere : ∀ k ∈ free, k ∈ parent.labels ∧ k ∉ labels
  full : ∀ k ∈ parent.labels, k ∈ labels ∨ k ∈ free
  freeExists : free ≠ []
  covered : log.map Records.ContestBatch.Entry.pair = (players.product labels).reverse

structure LoopState (v : Profile n) (tables : Id n → SuffixCut.Table n)
    (c : ContestData n) (w : World n) (won : List (Hand n)) : Prop where
  config : Configuration v tables w c.parent
  feasible : Feasible w c.parent
  old : Round w c.parent c.old c.log
  prices : Prices w c.parent c.players c.free c.cash c.first
  observer : ∀ i, hasAgent won i = false → LiveFor w c.parent c.log i (c.cash i)
  positive : ∀ i, zeroValue w.d < (c.cash i).read w.d
  retained : ∀ i, hasAgent c.first i = true → hasAgent won i = true
  agents : (won.map Hand.agent).Nodup
  labels : (won.map Hand.label).Nodup
  player : ∀ h ∈ won, h.agent ∈ c.players
  allowed : ∀ h ∈ won, h.label ∈ c.labels
  named : ∀ h ∈ won, h.record ∈ w.records.chain h.label
  inside : ∀ h ∈ won, ∀ a, w.records.score a h.record ≤ w.records.score a (cutoff w c.parent c.log won h.label)
  paid : ∀ h ∈ won, (c.cash h.agent).read w.d ≤ w.records.score h.agent h.record
  ef : ∀ h ∈ won, ∀ t ∈ won, w.records.score h.agent t.record ≤ w.records.score h.agent h.record

abbrev nested (c : ContestData n) (w : World n) (won : List (Hand n)) :=
  childCall w c.parent c.players c.labels c.log won

theorem LoopState.child_config {v : Profile n} {tables c w won} (st : LoopState v tables c w won) :
    Configuration v tables (owners w won) (nested c w won) := by
  have env := st.config.owners won st.named fun h hh =>
    (st.positive h.agent).trans_le (st.paid h hh)
  have growth := owners_changes w won st.config.separate st.named
  have before (k) (mem : k ∈ c.labels) (i) :
      zeroValue w.d < w.records.score i (cutoff w c.parent c.log won k) := by
    unfold cutoff
    cases res : rightmost w c.log won k with
    | none => exact st.config.positive k (c.sublabels k mem) i
    | some t =>
      have outside := (scan_facts st.config.valid res).2.2.1
      obtain ⟨_,name,_,exactValue⟩ := at_outsider_mark st.config.valid res (st.observer _ outside)
      obtain ⟨prior,e⟩ := List.getLast?_eq_some_iff.mp (st.config.ends k)
      have terminal : 2*k.val+1 ∈ w.records.chain k := by rw [e]; simp
      have high := ((st.config.zero k t.agent).trans_lt (st.positive t.agent)).trans_eq exactValue.symm
      exact (st.config.zero k i).symm.trans_lt (same_order st.config.valid terminal name high i)
  refine ⟨env.valid,env.separate,env.ends,env.zero,?_,?_,?_⟩
  · intro k
    exact (cutoff_named st.config.valid st.old won k).1
  · intro k mem i
    have lt : (Quantity.scalar zeroScalar).read w <
        (Quantity.entry i k (cutoff w c.parent c.log won k)).read w :=
      (zero_read w.d).trans_lt (before k mem i)
    have later := growth.strict (.scalar zeroScalar) (.entry i k (cutoff w c.parent c.log won k))
      (Nat.zero_le _) (cutoff_named st.config.valid st.old won k).1 lt
    exact (zero_read (owners w won).d).symm.trans_lt later
  · intro a
    cases e : won.find? (·.agent == a) <;> simp [nested,childCall,e,owners]

theorem LoopState.child_feasible {v : Profile n} {tables c w won} (st : LoopState v tables c w won) :
    Feasible (owners w won) (nested c w won) :=
  signed_feasible st.config.valid st.config.separate c.parent c.players c.labels c.log won st.agents
    st.labels st.allowed st.named (fun k => (cutoff_named st.config.valid st.old won k).1) st.inside st.ef

theorem LoopState.size {v : Profile n} {tables c w won} (st : LoopState v tables c w won) :
    won.length ≤ c.labels.length := by
  have sub : (won.map Hand.label).toFinset ⊆ c.labels.toFinset := by
    intro k hk
    obtain ⟨h,hh,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact List.mem_toFinset.mpr (st.allowed h hh)
  have bound := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup st.labels,List.length_map,List.toFinset_card_of_nodup c.labelUnique] at bound
  exact bound

theorem LoopState.child_size {v : Profile n} {tables c w won} (st : LoopState v tables c w won) :
    (nested c w won).agents.length = won.length := SubCoreMachine.child_size c.agentUnique st.agents st.player

end AzizMackenzie.SubCoreMachine
