import SubCoreChild

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

private theorem perm_of_size {X : Type} [DecidableEq X] {xs ys : List X} (dx : xs.Nodup)
    (dy : ys.Nodup) (incl : ∀ x ∈ xs, x ∈ ys) (length : xs.length = ys.length) : xs.Perm ys := by
  have sub : xs.toFinset ⊆ ys.toFinset := fun x hx => List.mem_toFinset.mpr (incl x (List.mem_toFinset.mp hx))
  have cards : ys.toFinset.card ≤ xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup dx,List.toFinset_card_of_nodup dy,length]
  have eq := Finset.eq_of_subset_of_card_le sub cards
  apply (List.perm_ext_iff_of_nodup dx dy).mpr
  intro x
  simpa only [List.mem_toFinset] using SetLike.ext_iff.mp eq x

structure Finished (v : Profile n) (tables : Id n → SuffixCut.Table n) (c : ContestData n)
    (start : World n) (y : Reply n) : Prop where
  config : Configuration v tables y.world c.parent
  feasible : Feasible y.world c.parent
  changes : Changes (fun i k => i ∈ c.players ∧ k ∈ c.labels) start y.world
  good : Good y.world c.parent y.hands
  roster : Represents y.hands c.players
  whole : ∃ h ∈ y.hands, h.record = c.parent.margin h.label

theorem After.finish {v : Profile n} {tables c w won y} (st : LoopState v tables c w won)
    (after : After v tables c w won y) (done : won.length = c.labels.length) :
    ∃ i k, c.players.find? (fun a => !hasAgent won a) = some i ∧
      favorite y.world i c.parent.margin c.free = some k ∧
      Finished v tables c w ⟨y.world,⟨i,k,c.parent.margin k⟩::y.hands⟩ := by
  have notFull : ∃ a ∈ c.players, hasAgent won a = false := by
    by_contra! all
    have sub : c.players.toFinset ⊆ (won.map Hand.agent).toFinset := fun a h =>
      List.mem_toFinset.mpr (holder_iff.mp (by simpa using all a (List.mem_toFinset.mp h)))
    have size := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup c.agentUnique,List.toFinset_card_of_nodup st.agents,
      List.length_map,done,c.count] at size
    omega
  have existsAgent : (c.players.find? (fun a => !hasAgent won a)).isSome :=
    List.find?_isSome.mpr (by simpa using notFull)
  obtain ⟨i,who⟩ := Option.isSome_iff_exists.mp existsAgent
  have missing : hasAgent won i = false := by simpa using List.find?_some (p:=fun a => !hasAgent won a) who
  have member := List.mem_of_find?_eq_some who
  have outside : hasAgent c.first i = false := by
    by_contra! yes
    have clash := st.retained i (by simpa using yes)
    simp [missing] at clash
  obtain ⟨k,pick⟩ : ∃ k, favorite y.world i c.parent.margin c.free = some k := by
    cases choice : favorite y.world i c.parent.margin c.free with
    | none => exact (c.freeExists ((favorite_none _ _ _ _).mp choice)).elim
    | some k => exact ⟨k,rfl⟩
  have gr := after.returned.good
  have perm : (y.hands.map Hand.label).Perm c.labels := perm_of_size gr.labels c.labelUnique
    (by intro l hl; obtain ⟨h,mem,rfl⟩ := List.mem_map.mp hl; exact gr.allowed h mem)
    (by simpa using after.size.trans done)
  have fresh : i ∉ y.hands.map Hand.agent := by
    intro h
    have present := (after.participants i).mpr (List.mem_map.mp h)
    simp [missing] at present
  have good := finish_good gr c.players c.free c.first c.cash after.prices after.member after.paid
    c.sublabels (fun l _ a => by
      rw [after.margins]
      exact (cutoff_named after.config.valid after.prior won l).2 a)
    c.elsewhere c.full (fun l hl => occupied_iff.mpr (perm.mem_iff.mpr hl))
    after.config.marginNames fresh member outside pick (fun l hl => by
      rw [after.margins]
      apply outsider_cap after.config.valid after.prior won missing l (after.observer _ missing)
      apply List.mem_map.mp
      rw [c.covered,List.mem_reverse]
      exact List.mem_product.mpr ⟨member,hl⟩)
  refine ⟨i,k,who,pick,after.config,after.feasible,after.changes.widen ?_,good,?_,⟨_,List.mem_cons_self,rfl⟩⟩
  · intro a l active
    obtain ⟨q,hq,e⟩ := List.mem_map.mp (holder_iff.mp active.1)
    exact ⟨e ▸ st.player q hq,active.2⟩
  · apply perm_of_size good.agents c.agentUnique
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | inList
      · exact member
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inList
        exact after.member q hq
    · simpa only [List.length_map,List.length_cons,after.size,done,c.count]

end AzizMackenzie.SubCoreMachine
