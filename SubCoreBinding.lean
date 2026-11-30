import SubCoreSigned

namespace AzizMackenzie.SubCoreMachine
open Records Records.ContestBatch
variable {n : ℕ}

/-- The signed matching supplies an anchor on a particular input. If its
owner's inherited benchmark is binding, that agent already won this label
in the initial marking pass. -/
theorem binding_wins {b : Book n} {phys margin last} (s : Sound b margin last phys)
    (agents labels : List (Id n)) (complete : b.log.map Entry.pair = (agents.product labels).reverse)
    (chosen : Id n) (k : Id n) (entry : ℕ) (inCrew : chosen ∈ agents) (asked : k ∈ labels)
    (present : entry ∈ b.state.chain k)
    (within : b.state.score chosen entry ≤ b.state.score chosen (margin k))
    (owner : b.target chosen < b.state.score chosen entry)
    (rivals : ∀ i ∈ agents, i ≠ chosen → b.state.score i entry < b.target i) :
    hasAgent (initialWinners (bookWorld b) b.log agents labels) chosen = true := by
  let w := bookWorld b
  have covered : (chosen,k) ∈ b.log.map Entry.pair := by
    rw [complete,List.mem_reverse]
    exact List.mem_product.mpr ⟨inCrew,asked⟩
  obtain ⟨e,he,pair⟩ := List.mem_map.mp covered
  have obs := s.live e he
  obtain ⟨r,marked⟩ : ∃ r, e.record = some r := by
    cases x : e.record with
    | some r => exact ⟨r,rfl⟩
    | none =>
      simp only [Satisfied,x,pair] at obs
      exact (not_lt_of_ge (owner.le.trans within) obs).elim
  simp only [Satisfied,marked,pair] at obs
  have eligible : Eligible b.log [] k r := ⟨e,he,congrArg Prod.snd pair,marked,rfl⟩
  have got : (rightmost w b.log [] k).isSome := scan_present.mpr ⟨r,obs.1,eligible⟩
  obtain ⟨h,hh⟩ := Option.isSome_iff_exists.mp got
  obtain ⟨label,name,_,⟨v,hv,identity,hit⟩,top⟩ := scan_facts s.valid hh
  have eq : h.agent = chosen := by
    by_contra ne
    have hmem : v.pair ∈ b.log.map Entry.pair := List.mem_map_of_mem hv
    rw [complete,List.mem_reverse,identity] at hmem
    have actor := (List.mem_product.mp hmem).1
    have exactValue := s.live v hv
    simp only [Satisfied,hit,identity] at exactValue
    have higher := same_order s.valid present name
      ((rivals h.agent actor ne).trans_eq exactValue.2.symm) chosen
    exact (not_lt_of_ge ((top r obs.1 eligible chosen).trans (obs.2.trans_le owner.le))) higher
  let wins := labels.filterMap (rightmost w b.log [])
  have member : h ∈ wins := List.mem_filterMap.mpr ⟨k,asked,hh⟩
  have first : (wins.find? (·.agent == chosen)).isSome :=
    List.find?_isSome.mpr ⟨h,member,by simpa using eq⟩
  obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp first
  exact List.any_eq_true.mpr ⟨t,List.mem_filterMap.mpr ⟨chosen,inCrew,found⟩,
    List.find?_some (p:=fun x : Hand n => x.agent == chosen) found⟩

end AzizMackenzie.SubCoreMachine
