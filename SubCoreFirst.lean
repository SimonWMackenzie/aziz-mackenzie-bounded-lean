import SubCoreScan
import SubCoreChanges

/-! Initial winner matches are selected from the actual marks returned by
the physical query pass. These records are worth their copied targets,
and an agent cannot prefer another winner's selected record. -/
namespace AzizMackenzie.SubCoreMachine

open Records Records.ContestBatch
variable {n : ℕ}

theorem same_order {w : World n} {phys} (v : Valid w.records phys) {k r s}
    (hr : r ∈ w.records.chain k) (hs : s ∈ w.records.chain k) {i : Id n}
    (lt : w.records.score i r < w.records.score i s) (j : Id n) :
    w.records.score j r < w.records.score j s := by
  have order {u t : ℕ} (hu : u ∈ w.records.chain k) (ht : t ∈ w.records.chain k)
      (rank : (w.records.chain k).idxOf u < (w.records.chain k).idxOf t) :
      w.records.Before u t := by
    have pair := List.pairwise_iff_getElem.mp (v.sorted k) _ _
      (List.idxOf_lt_length_of_mem hu) (List.idxOf_lt_length_of_mem ht) rank
    simpa only [List.getElem_idxOf] using pair
  rcases lt_trichotomy ((w.records.chain k).idxOf r) ((w.records.chain k).idxOf s) with h | h | h
  · exact (lt_asymm lt ((order hr hs h).2 i)).elim
  · have eq := (List.idxOf_inj hr).mp h
    exact (lt.ne (congrArg (w.records.score i) eq)).elim
  · exact (order hs hr h).2 j

theorem unequal_scores {w : World n} {phys} (v : Valid w.records phys) {k r s}
    (hr : r ∈ w.records.chain k) (hs : s ∈ w.records.chain k) (different : r ≠ s) (a : Id n) :
    w.records.score a r ≠ w.records.score a s := by
  have ranks : (w.records.chain k).idxOf r ≠ (w.records.chain k).idxOf s :=
    fun h => different ((List.idxOf_inj hr).mp h)
  rcases lt_or_gt_of_ne ranks with h | h
  · have ordered := List.pairwise_iff_getElem.mp (v.sorted k) _ _
      (List.idxOf_lt_length_of_mem hr) (List.idxOf_lt_length_of_mem hs) h
    simpa only [List.getElem_idxOf] using (ordered.2 a).ne'
  · have ordered := List.pairwise_iff_getElem.mp (v.sorted k) _ _
      (List.idxOf_lt_length_of_mem hs) (List.idxOf_lt_length_of_mem hr) h
    simpa only [List.getElem_idxOf] using (ordered.2 a).ne

theorem Changes.same_label_le {w y : World n} {phys T} (g : Changes T w y)
    (v : Valid w.records phys) {k r s} (hr : r ∈ w.records.chain k) (hs : s ∈ w.records.chain k)
    (a : Id n) (h : w.records.score a r ≤ w.records.score a s) :
    y.records.score a r ≤ y.records.score a s := by
  by_cases eq : r = s
  · rw [eq]
  · exact (g.strict (.entry a k r) (.entry a k s) hr hs
      (lt_of_le_of_ne h (unequal_scores v hr hs eq a))).le

theorem scan_unchanged {w y : World n} {phys T} (old : Valid w.records phys)
    (new : Valid y.records phys) (g : Changes T w y) (log : Log n) (won : List (Hand n))
    (k : Id n) (known : ∀ r, Eligible log won k r → r ∈ w.records.chain k) :
    rightmost y log won k = rightmost w log won k := by
  have chosen {u : World n} {h : Hand n} (hh : rightmost u log won k = some h) :
      lookupMark log won k h.record = some h := by
    obtain ⟨r,_,got⟩ := List.exists_of_findSome?_eq_some hh
    exact (lookup_facts got).2.1.symm ▸ got
  have eligible {u : World n} {h : Hand n} (hh : rightmost u log won k = some h) :
      Eligible log won k h.record := lookup_exists.mp (by rw [chosen hh]; rfl)
  cases a : rightmost w log won k <;> cases b : rightmost y log won k
  case none.none => rfl
  case none.some h =>
    have implies := scan_present.mpr ⟨h.record,known _ (eligible b),eligible b⟩
    rw [a] at implies
    cases implies
  case some.none h =>
    have mem := g.names k _ (known _ (eligible a))
    have implies := scan_present.mpr ⟨h.record,mem,eligible a⟩
    rw [b] at implies
    cases implies
  case some.some a' b' =>
    have ra := known _ (eligible a)
    have rb := known _ (eligible b)
    have la := (scan_facts old a).2.2.2.2 _ rb (eligible b) k
    have lb := (scan_facts new b).2.2.2.2 _ (g.names _ _ ra) (eligible a) k
    have eq : a'.record = b'.record := by
      by_contra ne
      have lt := lt_of_le_of_ne la (unequal_scores old ra rb ne k)
      exact (not_lt_of_ge lb) (g.strict (.entry k k _) (.entry k k _) ra rb lt)
    have ha := chosen a
    rw [eq,chosen b] at ha
    exact ha

theorem initial_origin {w : World n} {log : Log n} {agents labels : List (Id n)} {h}
    (mem : h ∈ initialWinners w log agents labels) :
    h.agent ∈ agents ∧ ∃ k ∈ labels, rightmost w log [] k = some h := by
  obtain ⟨i,hi,find⟩ := List.mem_filterMap.mp mem
  have agent : h.agent = i := by simpa using (List.find?_some find)
  exact ⟨agent.symm ▸ hi,List.mem_filterMap.mp (List.mem_of_find?_eq_some find)⟩

theorem initial_marks {b : Book n} {phys margin last} (snd : Sound b margin last phys)
    {agents labels : List (Id n)} {h} (mem : h ∈ initialWinners ⟨b.d,b.state⟩ b.log agents labels) :
    h.agent ∈ agents ∧ h.label ∈ labels ∧ h.record ∈ b.state.chain h.label ∧
    b.state.score h.agent h.record = b.target h.agent ∧
    (∀ j, b.state.score j h.record < b.state.score j (margin h.label)) ∧
    (∀ r ∈ b.state.chain h.label, Eligible b.log [] h.label r → ∀ j,
      b.state.score j h.record ≤ b.state.score j r) := by
  obtain ⟨agent,k,hk,rmost⟩ := initial_origin mem
  obtain ⟨label,name,_,⟨e,he,pair,marked⟩,compares⟩ := scan_facts snd.valid rmost
  subst k
  have claimed := snd.live e he
  simp only [Satisfied,marked,pair] at claimed
  have inside := snd.inside e he (by simp [marked])
  rw [pair] at inside
  exact ⟨agent,hk,name,claimed.2,
    same_order snd.valid name (snd.available _) (claimed.2.trans_lt inside),compares⟩

theorem initial_envy {b : Book n} {phys margin last} (snd : Sound b margin last phys)
    {players labels : List (Id n)} (all : b.log.map Entry.pair = (players.product labels).reverse)
    {h t} (held : h ∈ initialWinners ⟨b.d,b.state⟩ b.log players labels)
    (other : t ∈ initialWinners ⟨b.d,b.state⟩ b.log players labels) :
    b.state.score h.agent t.record ≤ b.state.score h.agent h.record := by
  obtain ⟨ha,_,_,value,_,_⟩ := initial_marks snd held
  obtain ⟨_,tk,_,_,within,cap⟩ := initial_marks snd other
  have attempted : (h.agent,t.label) ∈ b.log.map Entry.pair := by
    rw [all,List.mem_reverse]
    exact List.mem_product.mpr ⟨ha,tk⟩
  obtain ⟨e,he,pair⟩ := List.mem_map.mp attempted
  have yes := snd.live e he
  rw [value]
  cases mark : e.record with
  | none =>
    simp only [Satisfied,mark,pair] at yes
    exact (within h.agent).le.trans yes.le
  | some r =>
    simp only [Satisfied,mark,pair] at yes
    have can : Eligible b.log [] t.label r := ⟨e,he,congrArg Prod.snd pair,mark,rfl⟩
    exact (cap r yes.1 can h.agent).trans_eq yes.2

theorem initial_agents {w : World n} (log : Log n) {players labels : List (Id n)}
    (ns : players.Nodup) : ((initialWinners w log players labels).map Hand.agent).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_filterMap.mpr
  apply ns.imp
  intro a b neq h ha q hb
  have ha' : h.agent = a := by simpa using List.find?_some ha
  have hb' : q.agent = b := by simpa using List.find?_some hb
  intro eq
  exact neq (ha'.symm.trans (eq.trans hb'))

theorem initial_labels {w : World n} {phys} (valid : Valid w.records phys)
    (log : Log n) {players labels : List (Id n)} (ns : players.Nodup) :
    ((initialWinners w log players labels).map Hand.label).Nodup := by
  have noDup := List.Nodup.of_map Hand.agent (initial_agents (w:=w) (labels:=labels) log ns)
  apply (List.nodup_map_iff_inj_on noDup).mpr
  intro h hh q hq equal
  obtain ⟨_,k,hk,left⟩ := initial_origin hh
  obtain ⟨_,l,hl,right⟩ := initial_origin hq
  have a := (scan_facts valid left).1
  have b := (scan_facts valid right).1
  have kl : k = l := a.symm.trans (equal.trans b)
  rw [←kl] at right
  exact Option.some.inj (left.symm.trans right)

end AzizMackenzie.SubCoreMachine
