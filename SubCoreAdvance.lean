import SubCoreLast
import SubCoreTransfer

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

theorem After.advance {v : Profile n} {tables c w won y} (st : LoopState v tables c w won)
    (after : After v tables c w won y) (notFull : won.length ≠ c.labels.length) :
    ∃ k h, c.labels.find? (fun k => !occupied y.hands k) = some k ∧
      rightmost y.world c.log won k = some h ∧
      LoopState v tables c y.world (h::y.hands) ∧ (h::y.hands).length = won.length+1 := by
  have room := after.size.trans_lt (lt_of_le_of_ne st.size notFull)
  have available := empty_label c.labelUnique y.hands room
  have foundFree : (c.labels.find? (fun k => !occupied y.hands k)).isSome :=
    List.find?_isSome.mpr (by simpa using available)
  obtain ⟨k,chosen⟩ := Option.isSome_iff_exists.mp foundFree
  have free : occupied y.hands k = false := by
    simpa using List.find?_some (p:=fun l => !occupied y.hands l) chosen
  have allowed := List.mem_of_find?_eq_some chosen
  obtain ⟨h,hit,outsider,expanded⟩ := admission_of_return st.config.valid c.parent c.old won
    c.players c.labels c.log y after.changes after.config.valid st.old c.original after.participants
    after.returned.good c.covered c.cash after.observer after.positive k allowed free
  have here := at_outsider_mark after.config.valid hit (after.observer h.agent outsider)
  have added : ∀ i, hasAgent won i = true → hasAgent (h::y.hands) i = true := by
    intro i was
    obtain ⟨q,hq,e⟩ := (after.participants i).mp was
    exact List.any_eq_true.mpr ⟨q,List.mem_cons_of_mem _ hq,by simpa using e⟩
  have previous (i) (now : hasAgent (h::y.hands) i = false) : hasAgent won i = false := by
    by_contra! yes
    have clash := added i (by simpa using yes)
    simp [now] at clash
  have newAgent : h.agent ∈ c.players := by
    obtain ⟨e,he,pair,stamp⟩ := (scan_facts after.config.valid hit).2.2.2.1
    have tried := List.mem_map_of_mem (f:=Records.ContestBatch.Entry.pair) he
    rw [c.covered,List.mem_reverse,pair] at tried
    exact (List.mem_product.mp tried).1
  refine ⟨k,h,chosen,hit,?_,by simp [after.size]⟩
  refine ⟨after.config,after.feasible,after.prior,after.prices,
    fun i hi => after.observer i (previous _ hi),after.positive,
    fun i hi => added i (st.retained i hi),expanded.agents,expanded.labels,?_,
    expanded.allowed,expanded.named,?_,?_,expanded.envy⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | mem
    · exact newAgent
    · exact after.member t mem
  · intro t ht a
    have oldLimit := expanded.inside t ht a
    rw [after.margins] at oldLimit
    exact oldLimit.trans (release_marks after.config.valid after.prior won (h::y.hands) added _ _)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | mem
    · exact here.2.2.2.ge
    · exact after.paid t mem

theorem returns_safe {v : Profile n} {tables} (child : Run n) {limit}
    (smaller : MeetsCall v tables child limit) (c : ContestData n) (strict : c.labels.length < limit)
    (fuel : ℕ) (w : World n) (won : List (Hand n)) (st : LoopState v tables c w won)
    (enough : c.labels.length < fuel + won.length) :
    Safe v tables (Finished v tables c w)
      (returns child c.parent c.players c.labels c.free c.log fuel w won) := by
  induction fuel generalizing w won with
  | zero =>
    simp only [Nat.zero_add] at enough
    exact (Nat.not_lt_of_ge st.size enough).elim
  | succ d ih =>
    rw [returns]
    apply Safe.bind (P:=Progress v tables (owners w won) (nested c w won) (nested c w won).agents)
    · apply smaller
      · exact st.child_size.trans_lt (st.size.trans_lt strict)
      · exact st.child_size.trans_le st.size
      · exact c.agentUnique.filter _
      · exact c.labelUnique
      · exact st.child_config
      · exact st.child_feasible
    · intro y returned
      have after := st.after returned
      by_cases done : won.length = c.labels.length
      · obtain ⟨i,k,who,pick,final⟩ := after.finish st done
        simp only [if_pos done,who,pick]
        exact .ok final
      · obtain ⟨k,h,chosen,got,more,number⟩ := after.advance st done
        simp only [if_neg done,chosen,got]
        have lower : c.labels.length < d + (h::y.hands).length := by omega
        have recursive := ih y.world (h::y.hands) more lower
        have change := after.changes.widen (U:=fun i k => i ∈ c.players ∧ k ∈ c.labels) (by
          intro i l active
          obtain ⟨q,hq,e⟩ := List.mem_map.mp (holder_iff.mp active.1)
          exact ⟨e ▸ st.player q hq,active.2⟩)
        exact recursive.weaken (fun _ endState => {endState with changes := change.trans endState.changes})

end AzizMackenzie.SubCoreMachine
