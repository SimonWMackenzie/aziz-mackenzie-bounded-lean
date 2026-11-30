import SubCoreExpand
import SubCoreEntry
import SubCoreSigned

namespace AzizMackenzie.SubCoreMachine
open Records Records.ContestBatch
variable {n : ℕ}

theorem pass_targets {phys m ps} {w z : Book n} (pass : ContestQuery.Pass phys m ps w z)
    (b : Id n → Scalar) (dims : ∀ i, (b i).d ≤ w.d) (read : ∀ i, (b i).read w.d = w.target i) :
    ∀ i, (b i).read z.d = z.target i := by
  induction pass with
  | nil => exact read
  | @cons pair ps w y z head tail ih =>
    cases head with
    | skip => exact ih dims read
    | place =>
      apply ih (fun i => (dims i).trans (Nat.le_succ _))
      intro i
      exact ((b i).read_succ (dims i)).trans (congrArg (fun v => liftValue v 0) (read i))

noncomputable def stageTarget (w : World n) (f : Call n) (free : List (Id n)) (a : Id n) :
    Value w.d :=
  let b := (f.benchmark a).read w.d
  match favorite w a f.margin free with
  | none => b
  | some k => max b (w.records.score a (f.margin k))

theorem fixed_free_score {w : World n} {f : Call n} {old : List (Hand n)}
    (good : Good w f old) (sep : Separate w.records) {k : Id n} (free : occupied old k = false)
    (named : f.margin k ∈ w.records.chain k) (a : Id n) :
    (owners w old).records.score a (f.margin k) = liftValue (w.records.score a (f.margin k)) 0 := by
  let b : Scalar := ⟨w.d,w.records.score a (f.margin k)⟩
  have changes := owners_changes w old sep good.named
  have prev : (Quantity.entry a k (f.margin k)).read w = (Quantity.scalar b).read w :=
    (Scalar.read_birth b).symm
  have kept := changes.frozen (.entry a k (f.margin k)) (.scalar b) named (le_refl _) (by
    change ¬ (_ ∧ occupied old k = true)
    simp [free]) trivial prev
  change (owners _ _).records.score a (f.margin k) = b.read (w.d+1) at kept
  exact kept.trans ((b.read_succ (le_refl _)).trans (congrArg (fun v => liftValue v 0) (Scalar.read_birth b)))

theorem signed_above_target {w : World n} {f : Call n} {old : List (Hand n)}
    (good : Good w f old) (sep : Separate w.records) (dims : ∀ a, (f.benchmark a).d ≤ w.d)
    (named : ∀ k, f.margin k ∈ w.records.chain k) {free : List (Id n)}
    (uncontested : ∀ k ∈ free, k ∈ f.labels ∧ occupied old k = false) {h} (hh : h ∈ old) :
    stageTarget (owners w old) f free h.agent < (owners w old).records.score h.agent h.record := by
  rw [signed_own sep good.named good.labels hh]
  have compare {x y : Value w.d} (hxy : x ≤ y) : liftValue x 0 < liftValue y 1 := by
    rcases hxy.lt_or_eq with lt | rfl
    · exact lift_lt lt _ _
    · exact lift_self_lt (by norm_num)
  have beaten := compare (good.meets h hh)
  unfold stageTarget
  have copied : (f.benchmark h.agent).read (owners w old).d =
      liftValue ((f.benchmark h.agent).read w.d) 0 := (f.benchmark h.agent).read_succ (dims _)
  rw [copied]
  split
  · exact beaten
  · rename_i k choice
    obtain ⟨mem,_⟩ := favorite_spec _ _ _ _ choice
    obtain ⟨inside,notHeld⟩ := uncontested k mem
    exact max_lt beaten ((fixed_free_score good sep notHeld (named _) _).trans_lt
      (compare (good.free h hh k inside notHeld)))

theorem signed_strict {w : World n} {f : Call n} {old : List (Hand n)} (g : Good w f old)
    (s : Separate w.records) {h t} (hh : h ∈ old) (ht : t ∈ old) (ne : h ≠ t) :
    (owners w old).records.score h.agent t.record < (owners w old).records.score h.agent h.record := by
  have other : h.agent ≠ t.agent := fun eq => ne (List.inj_on_of_nodup_map g.agents hh ht eq)
  rw [signed_own s g.named g.labels hh,signed_rival s g.named g.labels hh ht other]
  rcases (g.envy h hh t ht).lt_or_eq with lt | eq
  · exact lift_lt lt _ _
  · rw [eq]
    exact lift_self_lt (by norm_num)

noncomputable def startBook (w : World n) (f : Call n) (old : List (Hand n))
    (free : List (Id n)) : Book n :=
  let s := owners w old
  ⟨s.d,s.records,stageTarget s f free,[]⟩

/-- Reconstruct the assumptions for the alternating argument from this
actual marking pass. In particular the previously allocated owner marked
every occupied label that he held, at or beyond his old position. -/
theorem round_from_pass {phys} (w : World n) (f : Call n) (old : List (Hand n))
    (players labels free : List (Id n)) (valid : Valid w.records phys) (separate : Separate w.records)
    (good : Good w f old) (names : ∀ k, f.margin k ∈ w.records.chain k)
    (dims : ∀ i, (f.benchmark i).d ≤ w.d)
    (freeOnly : ∀ k ∈ free, k ∈ f.labels ∧ occupied old k = false)
    (participate : ∀ x ∈ old, x.agent ∈ players ∧ x.label ∈ labels)
    {z : Book n} {last} (hist : ContestQuery.Pass phys f.margin (players.product labels)
      (startBook w f old free) z) (sound : Sound z f.margin last phys)
    (attempted : z.log.map Entry.pair = (players.product labels).reverse) :
    Round (bookWorld z) f old z.log := by
  let s := owners w old
  let b := startBook w f old free
  have sv : Valid b.state phys := valid.own _ _
  have ss : Separate b.state := separate.refine _
  have changes := pass_changes hist sv ss
  let cash := fun i => (⟨b.d,b.target i⟩ : Scalar)
  have amount := pass_targets hist cash (fun _ => le_rfl) (fun i => Scalar.read_birth (cash i))
  have c0 := owners_changes w old separate good.named
  have ownsName (h : Hand n) (hh : h ∈ old) := changes.names h.label h.record (good.named h hh)
  have within (h : Hand n) (hh : h ∈ old) (a : Id n) :
      z.state.score a h.record ≤ z.state.score a (f.margin h.label) :=
    changes.same_label_le sv (good.named h hh) (names _) a
      (c0.same_label_le valid (good.named h hh) (names _) a (good.inside h hh a))
  have holds (h : Hand n) (hh : h ∈ old) : z.target h.agent < z.state.score h.agent h.record := by
    have hi := signed_above_target good separate dims names freeOnly hh
    have initial : (Quantity.scalar (cash h.agent)).read (bookWorld b) <
        (Quantity.entry h.agent h.label h.record).read (bookWorld b) := by
      change (cash h.agent).read b.d < s.records.score h.agent h.record
      rw [show (cash h.agent).read b.d = b.target h.agent from Scalar.read_birth _]
      exact hi
    exact (amount h.agent) ▸ changes.strict (.scalar (cash h.agent)) (.entry h.agent h.label h.record)
      (le_refl _) (good.named h hh) initial
  refine ⟨good.agents,good.labels,ownsName,fun k => changes.names _ _ (names _),within,?_,?_,?_⟩
  · intro h hh q hq ne
    exact changes.strict (.entry h.agent q.label q.record) (.entry h.agent h.label h.record)
      (good.named q hq) (good.named h hh) (signed_strict good separate hh hq ne)
  · intro h hh
    have seen : (h.agent,h.label) ∈ z.log.map Entry.pair := by
      rw [attempted,List.mem_reverse]
      exact List.mem_product.mpr (participate h hh)
    obtain ⟨e,he,pair⟩ := List.mem_map.mp seen
    have obs := sound.live e he
    cases hit : e.record with
    | none =>
      simp only [Satisfied,hit,pair] at obs
      exact (not_lt_of_ge ((holds h hh).le.trans (within h hh _)) obs).elim
    | some rid =>
      simp only [Satisfied,hit,pair] at obs
      exact ⟨e,he,pair,rid,hit,fun a => (same_order sound.valid obs.1 (ownsName h hh)
        (obs.2.trans_lt (holds h hh)) a).le⟩
  · intro e he rid hit
    have obs := sound.live e he
    simp only [Satisfied,hit] at obs
    have inside := sound.inside e he (by simp [hit])
    exact ⟨obs.1,fun a => (same_order sound.valid obs.1 (sound.available _)
      (obs.2.trans_lt inside) a).le⟩

end AzizMackenzie.SubCoreMachine
