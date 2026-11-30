import SubCoreLoop

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

def contestants (f : Call n) (old : List (Hand n)) (i : Id n) :=
  f.agents.filter (fun a => a == i || hasAgent old a)
def contested (f : Call n) (old : List (Hand n)) := f.labels.filter (occupied old)
def unallocated (f : Call n) (old : List (Hand n)) := f.labels.filter (fun k => !occupied old k)

structure StageShape (f : Call n) (old : List (Hand n)) (done : List (Id n)) (i : Id n) : Prop where
  contestantsPerm : (contestants f old i).Perm (done++[i])
  contestedPerm : (contested f old).Perm (old.map Hand.label)
  agentUnique : (contestants f old i).Nodup
  labelUnique : (contested f old).Nodup
  count : (contestants f old i).length = (contested f old).length + 1
  free : unallocated f old ≠ []

theorem stage_shape {w : World n} {f old done i} (good : Good w f old) (rep : Represents old done)
    (da : f.agents.Nodup) (dl : f.labels.Nodup) (fresh : i ∉ done) (new : i ∈ f.agents)
    (inside : ∀ a ∈ done, a ∈ f.agents) (room : done.length < f.labels.length) :
    StageShape f old done i := by
  have doneNd := rep.nodup good.agents
  have nd : (i::done).Nodup := List.nodup_cons.mpr ⟨fresh,doneNd⟩
  have ap : (contestants f old i).Perm (i::done) := by
    apply (List.perm_ext_iff_of_nodup (da.filter _) nd).mpr
    intro a
    change a ∈ f.agents.filter _ ↔ _
    simp only [List.mem_filter,Bool.or_eq_true,beq_iff_eq,rep.member,List.mem_cons]
    exact ⟨And.right,fun h => ⟨h.elim (fun eq => eq ▸ new) (inside a),h⟩⟩
  have lp : (contested f old).Perm (old.map Hand.label) := by
    apply (List.perm_ext_iff_of_nodup (dl.filter _) good.labels).mpr
    intro l
    change l ∈ f.labels.filter _ ↔ _
    rw [List.mem_filter,occupied_iff]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact good.allowed x hx
  have ne : unallocated f old ≠ [] := by
    obtain ⟨k,hk,nk⟩ := empty_label dl old (rep.size.trans_lt room)
    have yes : k ∈ unallocated f old := List.mem_filter.mpr ⟨hk,by simp [nk]⟩
    exact fun eq => by rw [eq] at yes; cases yes
  refine ⟨ap.trans (by simpa using (List.perm_middle (a:=i) (l₁:=done) (l₂:=[])).symm),lp,
    da.filter _,dl.filter _,?_,ne⟩
  rw [ap.length_eq,lp.length_eq,List.length_cons,List.length_map,rep.size]

def makeContest (f : Call n) (old : List (Hand n)) (done : List (Id n)) (i : Id n)
    (shape : StageShape f old done i) (log : Log n) (first : List (Hand n)) (cash : Id n → Scalar)
    (full : log.map Records.ContestBatch.Entry.pair = ((contestants f old i).product (contested f old)).reverse) :
    ContestData n where
  parent := f
  old := old
  players := contestants f old i
  labels := contested f old
  free := unallocated f old
  log := log
  first := first
  cash := cash
  agentUnique := shape.agentUnique
  labelUnique := shape.labelUnique
  count := shape.count
  participants _ mem := (List.mem_filter.mp mem).1
  original k := shape.contestedPerm.mem_iff.trans List.mem_map
  sublabels _ mem := (List.mem_filter.mp mem).1
  elsewhere k hk := by
    obtain ⟨allow,fr⟩ := List.mem_filter.mp hk
    exact ⟨allow,fun held => by
      have used := (List.mem_filter.mp held).2
      simp [used] at fr⟩
  full k hk := by
    by_cases taken : occupied old k = true
    · exact .inl (List.mem_filter.mpr ⟨hk,taken⟩)
    · exact .inr (List.mem_filter.mpr ⟨hk,by simpa using taken⟩)
  freeExists := shape.free
  covered := full

end AzizMackenzie.SubCoreMachine
