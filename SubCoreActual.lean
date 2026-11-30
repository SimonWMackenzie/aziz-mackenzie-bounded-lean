import SubCoreLoopStart
import SubCoreAdvance

/-! Total correctness of the concrete inductive call, from the zero
benchmark root on the cutter's measured physical labels. -/
namespace AzizMackenzie.SubCoreMachine
open Records Records.ContestBatch Target
variable {n : ℕ}

theorem stage_safe {v : Profile n} {tables start f done y}
    (prev : Progress v tables start f done y) (base : Configuration v tables start f)
    (feasible : Feasible start f) (da : f.agents.Nodup) (dl : f.labels.Nodup)
    (child : Run n) {limit} (recurse : MeetsCall v tables child limit)
    (i : Id n) (member : i ∈ f.agents) (new : i ∉ done)
    (handled : ∀ a ∈ done, a ∈ f.agents) (room : done.length < f.labels.length)
    (smaller : done.length < limit) :
    Safe v tables (Progress v tables start f (done++[i])) (stage child start f y.world y.hands i) := by
  let old := y.hands
  have shape := stage_shape prev.good prev.roster da dl new member handled room
  cases pick : favorite start i f.margin f.labels with
  | none =>
    have no := (favorite_none _ _ _ _).mp pick
    simp [no] at room
  | some k =>
    by_cases vacant : occupied old k = false
    · exact uncontested_stage prev base feasible child i member new pick vacant
    · have used : occupied y.hands k = true := by simpa [old] using vacant
      let ps := contestants f old i
      let ls := contested f old
      let fs := unallocated f old
      let b := stageBook y.world f old
      let cash := originalPrices b
      simp only [stage,pick,used,Bool.not_true,Bool.false_eq_true,if_false]
      change Safe v tables (Progress v tables start f (done++[i]))
        (.mark f.margin ps ls b (fun z => returns child f ps ls fs z.log (ls.length+1)
          (bookWorld z) (initialWinners (bookWorld z) z.log ps ls)))
      have signed : Configuration v tables (bookWorld b) f := signed_config prev.config prev.good shape
      apply Safe.mark (fun l => 2*l.val+1) (shape.agentUnique.product shape.labelUnique)
        (stage_sound signed shape) (by simp [b,stageBook,startBook])
      intro z sound seen hist
      have complete : z.log.map Entry.pair = (ps.product ls).reverse := by simpa [b,stageBook,startBook] using seen
      let first := initialWinners (bookWorld z) z.log ps ls
      let c := makeContest f old done i shape z.log first cash complete
      have oldActor (h) (hh : h ∈ old) : h.agent ∈ done :=
        (prev.roster.member _).mp (has_holder hh)
      have initial : LoopState v tables c (bookWorld z) first :=
        initial_loop prev.config prev.feasible prev.good (fun h hh => handled _ (oldActor h hh))
          shape sound hist complete
      have labelsCount : c.labels.length = done.length :=
        shape.contestedPerm.length_eq.trans ((List.length_map ..).trans prev.roster.size)
      have result := returns_safe child recurse c (labelsCount.trans_lt smaller) (c.labels.length+1)
        (bookWorld z) first initial (by omega)
      apply result.weaken
      intro out result
      have broaden (a l : Id n) (h : a ∈ c.players ∧ l ∈ c.labels) :
          a ∈ done++[i] ∧ l ∈ f.labels := ⟨shape.contestantsPerm.mem_iff.mp h.1,c.sublabels _ h.2⟩
      have before := prev.changes.widen (U:=fun a l => a ∈ done++[i] ∧ l ∈ f.labels)
        (fun _ _ h => ⟨List.mem_append_left _ h.1,h.2⟩)
      have own := (owners_changes y.world old prev.config.separate prev.good.named).widen
        (U:=fun a l => a ∈ done++[i] ∧ l ∈ f.labels) (by
          rintro a l ⟨actor,label⟩
          obtain ⟨h,hh,e⟩ := List.mem_map.mp (occupied_iff.mp label)
          exact ⟨List.mem_append_left _ ((prev.roster.member _).mp actor),e ▸ prev.good.allowed h hh⟩)
      have pass := (pass_changes hist signed.valid signed.separate).widen
        (U:=fun a l => a ∈ done++[i] ∧ l ∈ f.labels) (fun a l tried => broaden a l (List.mem_product.mp tried))
      exact ⟨result.config,((before.trans own).trans pass).trans (result.changes.widen broaden),
        result.feasible,result.good,result.roster.trans shape.contestantsPerm,fun _ => result.whole⟩

theorem stages_safe {v : Profile n} {tables} (start : World n) (f : Call n) (child : Run n)
    {limit} (recurse : MeetsCall v tables child limit)
    (cfg : Configuration v tables start f) (feasible : Feasible start f)
    (da : f.agents.Nodup) (dl : f.labels.Nodup) (fit : f.agents.length ≤ f.labels.length)
    (depth : f.agents.length ≤ limit) (remaining done : List (Id n))
    (split : done++remaining = f.agents) (y : Reply n) (p : Progress v tables start f done y) :
    Safe v tables (Progress v tables start f f.agents) (stages child start f remaining y) := by
  induction remaining generalizing done y with
  | nil =>
    have same : done = f.agents := by simpa using split
    exact .ok (same ▸ p)
  | cons i rest ih =>
    have unique : (done++i::rest).Nodup := split ▸ da
    obtain ⟨_,_,disjoint⟩ := List.nodup_append.mp unique
    have new : i ∉ done := fun hi => disjoint _ hi _ List.mem_cons_self rfl
    have inside (a) (h : a ∈ done) := split ▸ List.mem_append_left (i::rest) h
    have member : i ∈ f.agents := split ▸ List.mem_append_right done List.mem_cons_self
    have len := congrArg List.length split
    simp only [List.length_append,List.length_cons] at len
    rw [stages]
    apply Safe.bind (stage_safe p cfg feasible da dl child recurse i member new inside (by omega) (by omega))
    intro next progress
    exact ih (done++[i]) (by simpa [List.append_assoc] using split) next progress

theorem run_total (v : Profile n) (tables : Id n → SuffixCut.Table n) (d : ℕ) :
    MeetsCall v tables (run d) d := by
  induction d with
  | zero =>
    intro w f lt
    omega
  | succ d ih =>
    intro w f lt fit da dl cfg fe
    exact stages_safe w f (run d) ih cfg fe da dl fit (by omega) f.agents [] rfl
      ⟨w,[]⟩ (Progress.start cfg fe)

theorem concrete_root (v : Profile n) (cutter : Id n) (tables : Id n → SuffixCut.Table n)
    (valid : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (ord : ∀ k, IntervalLists.Ordered ((tables k).map Physical.Cell.ends)) :
    let w : World n := ⟨0,RootMeasured.initial tables⟩
    let f := rootRequest cutter
    Safe v tables (Progress v tables w f f.agents) (run (n+1) w f) := by
  let w : World n := ⟨0,RootMeasured.initial tables⟩
  let f := rootRequest cutter
  have maxSize : f.agents.length ≤ n := (root_small cutter).1
  have labels : f.labels.length = n := by simp [f,rootRequest]
  exact run_total v tables _ w f (by omega) (maxSize.trans_eq labels.symm)
    ((List.nodup_finRange n).filter _) (List.nodup_finRange n)
    (initial_configuration v cutter tables valid ord) (root_feasible _ _)

end AzizMackenzie.SubCoreMachine
