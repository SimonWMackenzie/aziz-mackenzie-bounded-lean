import SubCoreConfig
import SubCoreBinding
import SubCoreMargins
import SubCoreRoster

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

structure Anchor (w : World n) (f : Call n) (a : Id n) where
  label : Id n
  rid : ℕ
  allowed : label ∈ f.labels
  named : rid ∈ w.records.chain label
  inside : ∀ i, w.records.score i rid ≤ w.records.score i (f.margin label)
  owner : (f.benchmark a).read w.d < w.records.score a rid
  rival : ∀ j ∈ f.agents, j ≠ a → w.records.score j rid < (f.benchmark j).read w.d

def Feasible (w : World n) (f : Call n) : Prop :=
  ∀ a ∈ f.agents, (f.benchmark a).read w.d = zeroValue w.d ∨ Nonempty (Anchor w f a)

theorem Feasible.grow {w y : World n} {phys f T} (f0 : Feasible w f) (c : Changes T w y)
    (valid : Valid w.records phys) (base : ∀ k, f.margin k ∈ w.records.chain k)
    (dim : ∀ i, (f.benchmark i).d ≤ w.d) : Feasible y f := by
  intro a ha
  rcases f0 a ha with free | hasAnchor
  · left
    have eq : (Quantity.scalar (f.benchmark a)).read w = (Quantity.scalar zeroScalar).read w :=
      free.trans (zero_read _).symm
    exact (c.frozen (.scalar (f.benchmark a)) (.scalar zeroScalar) (dim _) (Nat.zero_le _)
      trivial trivial eq).trans (zero_read _)
  · right
    let anchor := Classical.choice hasAnchor
    exact ⟨⟨anchor.label,anchor.rid,anchor.allowed,c.names _ _ anchor.named,
      fun i => c.same_label_le valid anchor.named (base _) i (anchor.inside i),
      c.strict (.scalar (f.benchmark a)) (.entry a anchor.label anchor.rid)
        (dim _) anchor.named anchor.owner,
      fun j hj ne => c.strict (.entry j anchor.label anchor.rid) (.scalar (f.benchmark j))
        anchor.named (dim _) (anchor.rival j hj ne)⟩⟩

theorem Feasible.affordable {v : Profile n} {tables w f} (f0 : Feasible w f)
    (cfg : Configuration v tables w f) (nonempty : f.labels ≠ []) {a} (ha : a ∈ f.agents) :
    Affordable w f a := by
  rcases f0 a ha with free | hasAnchor
  · obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil f.labels nonempty
    exact ⟨k,hk,free.trans_le (cfg.positive k hk a).le⟩
  · let anchor := Classical.choice hasAnchor
    exact ⟨anchor.label,anchor.allowed,anchor.owner.le.trans (anchor.inside a)⟩

theorem root_feasible (w : World n) (cutter : Id n) : Feasible w (rootRequest cutter) :=
  fun _ _ => .inl (zero_read _)

theorem signed_feasible {w : World n} {phys} (valid : Valid w.records phys)
    (sep : Separate w.records) (f : Call n) (players labels : List (Id n)) (log : Log n)
    (won : List (Hand n)) (agents : (won.map Hand.agent).Nodup) (distinct : (won.map Hand.label).Nodup)
    (allowed : ∀ h ∈ won, h.label ∈ labels) (named : ∀ h ∈ won, h.record ∈ w.records.chain h.label)
    (margins : ∀ k, cutoff w f log won k ∈ w.records.chain k)
    (inside : ∀ h ∈ won, ∀ i, w.records.score i h.record ≤ w.records.score i (cutoff w f log won h.label))
    (envy : ∀ h ∈ won, ∀ q ∈ won, w.records.score h.agent q.record ≤ w.records.score h.agent h.record) :
    Feasible (owners w won) (childCall w f players labels log won) := by
  intro a ha
  have member (i) (hi : i ∈ (childCall w f players labels log won).agents) :
      ∃ h ∈ won, h.agent = i := List.mem_map.mp (holder_iff.mp (List.mem_filter.mp hi).2)
  obtain ⟨h,hh,rfl⟩ := member a ha
  have signed := guard_child w f players labels log won sep named agents distinct envy hh
  have growth := owners_changes w won sep named
  refine .inr ⟨⟨h.label,h.record,allowed h hh,named h hh,
    fun i => growth.same_label_le valid (named h hh) (margins _) i (inside h hh i),signed.1,?_⟩⟩
  intro j hj ne
  obtain ⟨q,hq,rfl⟩ := member j hj
  exact (guard_child w f players labels log won sep named agents distinct envy hq).2 h hh ne

end AzizMackenzie.SubCoreMachine
