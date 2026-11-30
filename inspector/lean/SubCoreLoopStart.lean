import SubCoreStageShape

namespace AzizMackenzie.SubCoreMachine
open Records Records.ContestBatch Target
variable {n : ℕ}

noncomputable abbrev stageBook (w : World n) (f : Call n) (old : List (Hand n)) :=
  startBook w f old (unallocated f old)

noncomputable def originalPrices (b : Book n) : Id n → Scalar := fun i => ⟨b.d,b.target i⟩

theorem signed_config {v : Profile n} {tables w f old done i}
    (cfg : Configuration v tables w f) (g : Good w f old) (shape : StageShape f old done i) :
    Configuration v tables (owners w old) f := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ shape.free
  have avail := List.mem_filter.mp hk
  apply cfg.owners old g.named
  intro h hh
  exact (cfg.positive k avail.1 h.agent).trans_le (g.free h hh k avail.1 (by simpa using avail.2))

theorem positive_targets {v : Profile n} {tables w f old done i}
    (cfg : Configuration v tables (owners w old) f) (shape : StageShape f old done i) :
    ∀ a, zeroValue (stageBook w f old).d < (stageBook w f old).target a := by
  intro a
  let s := owners w old
  change zeroValue s.d < stageTarget s f (unallocated f old) a
  unfold stageTarget
  cases pick : favorite s a f.margin (unallocated f old) with
  | none => exact (shape.free ((favorite_none _ _ _ _).mp pick)).elim
  | some k =>
    obtain ⟨hk,_⟩ := favorite_spec _ _ _ _ pick
    exact (cfg.positive k (List.mem_filter.mp hk).1 a).trans_le (le_max_right _ _)

theorem stage_sound {v : Profile n} {tables w f old done i}
    (cfg : Configuration v tables (owners w old) f) (shape : StageShape f old done i) :
    Sound (stageBook w f old) f.margin (fun k => 2*k.val+1) (RecordQuery.physical v tables) := by
  refine ⟨cfg.valid,cfg.separate,cfg.marginNames,cfg.ends,?_,by simp [stageBook,startBook],
    by simp [stageBook,startBook],.nil⟩
  intro k a
  exact (cfg.zero k a).trans_lt (positive_targets cfg shape a)

theorem initial_loop {v : Profile n} {tables w f old done i}
    (cfg : Configuration v tables w f) (feasible : Feasible w f) (g : Good w f old)
    (contained : ∀ h ∈ old, h.agent ∈ f.agents)
    (shape : StageShape f old done i) {z : Book n}
    (sound : Sound z f.margin (fun k => 2*k.val+1) (RecordQuery.physical v tables))
    (hist : ContestQuery.Pass (RecordQuery.physical v tables) f.margin
      ((contestants f old i).product (contested f old)) (stageBook w f old) z)
    (all : z.log.map Entry.pair = ((contestants f old i).product (contested f old)).reverse) :
    let first := initialWinners (bookWorld z) z.log (contestants f old i) (contested f old)
    let c := makeContest f old done i shape z.log first (originalPrices (stageBook w f old)) all
    LoopState v tables c (bookWorld z) first := by
  let b := stageBook w f old
  let ps := contestants f old i
  let ls := contested f old
  let fs := unallocated f old
  let first := initialWinners (bookWorld z) z.log ps ls
  let cash := originalPrices b
  let c := makeContest f old done i shape z.log first cash all
  change LoopState v tables c (bookWorld z) first
  have prior : Configuration v tables (bookWorld b) f := signed_config cfg g shape
  have p := positive_targets prior shape
  have current := prior.pass hist p
  have growth := pass_changes hist prior.valid prior.separate
  have signed := owners_changes w old cfg.separate g.named
  have ready : Feasible (bookWorld b) f := feasible.grow signed cfg.valid cfg.marginNames cfg.dims
  have later := ready.grow growth prior.valid prior.marginNames prior.dims
  have nums := pass_targets hist cash (fun _ => le_rfl) (fun a => Scalar.read_birth (cash a))
  have freeOnly (k) (hk : k ∈ fs) : k ∈ f.labels ∧ occupied old k = false :=
    ⟨(List.mem_filter.mp hk).1,by simpa using (List.mem_filter.mp hk).2⟩
  have round := round_from_pass w f old ps ls fs cfg.valid cfg.separate g cfg.marginNames cfg.dims
    freeOnly (fun a ha => ⟨List.mem_filter.mpr ⟨contained a ha,by simp [has_holder ha]⟩,
      shape.contestedPerm.mem_iff.mpr (List.mem_map_of_mem (f:=Hand.label) ha)⟩) hist sound all
  have prices0 : Prices (bookWorld b) f ps fs cash first := prices_at_launch _ _ _ _ shape.free first (by
    intro a ha out k pick
    exact initial_outsider_affords v tables (bookWorld b) f prior ready ps ls fs
      c.participants c.full b rfl (fun _ => rfl) hist sound all a k ha pick
      (fun l hl => (freeOnly l hl).1) out)
  have prices := prices0.grow growth prior.dims prior.marginNames (by
    intro a ha k hk member
    exact (c.elsewhere k hk).2 (List.mem_product.mp member).2)
  refine ⟨current,later,round,prices,?_,?_,fun _ => id,initial_agents z.log shape.agentUnique,
    initial_labels sound.valid z.log shape.agentUnique,?_,?_,?_,?_,?_,?_⟩
  · intro a outsider
    change LiveFor (bookWorld z) f z.log a (cash a)
    intro e he eq
    have obs := sound.live e he
    have scalar := nums a
    cases mark : e.record <;> simpa only [Satisfied,mark,eq,bookWorld,scalar] using obs
  · intro a
    have larger := sound.positive a a
    rw [←nums a] at larger
    exact (current.zero a a).symm.trans_lt larger
  · intro h hh
    exact (initial_marks sound hh).1
  · intro h hh
    exact (initial_marks sound hh).2.1
  · intro h hh
    exact (initial_marks sound hh).2.2.1
  · intro h hh
    exact initial_inside sound ps ls f (fun _ => rfl) first hh
  · intro h hh
    exact ((nums h.agent).trans (initial_marks sound hh).2.2.2.1.symm).le
  · exact fun _ hh _ hq => initial_envy sound all hh hq

end AzizMackenzie.SubCoreMachine
