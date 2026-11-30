import SubCorePositions
import Alternating

/-! A free contested input in an actual child return has a surviving
nonwinner mark. The finite alternating argument is instantiated with the
old and current lists of actual holdings and the current concrete margin. -/
namespace AzizMackenzie.SubCoreMachine
open Records
variable {n : ℕ}

structure Round (w : World n) (f : Call n) (old : List (Hand n)) (log : Log n) : Prop where
  agents : (old.map Hand.agent).Nodup
  labels : (old.map Hand.label).Nodup
  names : ∀ h ∈ old, h.record ∈ w.records.chain h.label
  base : ∀ k, f.margin k ∈ w.records.chain k
  inside : ∀ h ∈ old, ∀ i, w.records.score i h.record ≤ w.records.score i (f.margin h.label)
  strict : ∀ h ∈ old, ∀ t ∈ old, h ≠ t → w.records.score h.agent t.record < w.records.score h.agent h.record
  marked : ∀ h ∈ old, ∃ e ∈ log, e.pair = (h.agent,h.label) ∧ ∃ r, e.record = some r ∧
      ∀ a, w.records.score a r ≤ w.records.score a h.record
  inLog : ∀ e ∈ log, ∀ r, e.record = some r → r ∈ w.records.chain e.pair.2 ∧
      ∀ a, w.records.score a r ≤ w.records.score a (f.margin e.pair.2)

theorem Round.grow {w y : World n} {phys T f xs log} (v : Valid w.records phys)
    (r : Round w f xs log) (g : Changes T w y) : Round y f xs log := by
  refine ⟨r.agents,r.labels,fun h hh => g.names _ _ (r.names h hh),fun k => g.names _ _ (r.base k),
    fun h hh i => g.same_label_le v (r.names h hh) (r.base _) i (r.inside h hh i),
    fun h hh t ht ne => g.strict (.entry h.agent t.label t.record) (.entry h.agent h.label h.record)
      (r.names t ht) (r.names h hh) (r.strict h hh t ht ne),?_,?_⟩
  · intro h hh
    obtain ⟨e,he,pair,a,hit,bound⟩ := r.marked h hh
    have name := (r.inLog e he a hit).1
    rw [pair] at name
    exact ⟨e,he,pair,a,hit,fun i => g.same_label_le v name (r.names h hh) i (bound i)⟩
  · intro e he a hit
    obtain ⟨name,bound⟩ := r.inLog e he a hit
    exact ⟨g.names _ _ name,fun i => g.same_label_le v name (r.base _) i (bound i)⟩

private abbrev Member (xs : List (Hand n)) := ↥xs.toFinset
private theorem isMember {xs : List (Hand n)} (h : Member xs) : h.val ∈ xs :=
  List.mem_toFinset.mp h.property

theorem free_admission {w : World n} {phys} (valid : Valid w.records phys)
    (f child : Call n) (old won ys : List (Hand n)) (log : Log n)
    (r : Round w f old log) (good : Good w child ys)
    (inputs : ∀ k, k ∈ child.labels ↔ ∃ x ∈ old, x.label = k)
    (who : ∀ i, hasAgent won i = true ↔ ∃ x ∈ ys, x.agent = i)
    (starts : ∀ k, child.margin k = ((rightmost w log won k).map Hand.record).getD (f.margin k))
    (k : Id n) (allowed : k ∈ child.labels) (free : occupied ys k = false) :
    ∃ h, rightmost w log won k = some h := by
  classical
  let src (y : Member ys) : Member old :=
    ⟨(Classical.choose ((inputs _).mp (good.allowed y.val (isMember y)))),
     List.mem_toFinset.mpr (Classical.choose_spec ((inputs _).mp (good.allowed y.val (isMember y)))).1⟩
  have srcLabel (y : Member ys) : (src y).val.label = y.val.label :=
    (Classical.choose_spec ((inputs _).mp (good.allowed y.val (isMember y)))).2
  have insideMark {a : Id n} {h : Hand n} (hh : rightmost w log won a = some h) :
      h.record ∈ w.records.chain a ∧ ∀ i, w.records.score i h.record ≤ w.records.score i (f.margin a) := by
    obtain ⟨_,name,_,⟨e,he,pair,hit⟩,_⟩ := scan_facts valid hh
    have cap := (r.inLog e he h.record hit).2
    rw [pair] at cap
    exact ⟨name,cap⟩
  have marginInfo (a : Id n) : child.margin a ∈ w.records.chain a ∧
      index w a (f.margin a) ≤ index w a (child.margin a) := by
    rw [starts]
    cases q : rightmost w log won a with
    | none => exact ⟨r.base a,le_rfl⟩
    | some h =>
      obtain ⟨name,cap⟩ := insideMark q
      exact ⟨name,(index_order valid (r.base _) name a).mpr (cap a)⟩
  let p := position w f.margin
  let c : Contest (Member old) (Member ys) (Id n) (Value w.d) :=
    { owner := fun x => x.val.agent,participant := fun y => y.val.agent,source := src
      oldPos := fun x => p x.val.label x.val.record,newPos := fun y => p y.val.label y.val.record
      margin := fun x => p x.val.label (child.margin x.val.label)
      marked := fun x => (rightmost w log won x.val.label).isSome
      value := fun i x => atPosition w f.margin i x.val.label }
  have oldI (x : Member old) := (index_order valid (r.base _) (r.names x.val (isMember x)) x.val.agent).mpr
    (r.inside x.val (isMember x) x.val.agent)
  have newM (y : Member ys) := (index_order valid (marginInfo y.val.label).1
    (good.named y.val (isMember y)) y.val.agent).mpr (good.inside y.val (isMember y) y.val.agent)
  have readOld (x : Member old) (i) := read_position f.margin (r.names x.val (isMember x)) (oldI x) i
  have readNew (y : Member ys) (i) := read_position f.margin (good.named y.val (isMember y))
    ((marginInfo _).2.trans (newM y)) i
  have readMargin (a : Id n) (i) := read_position f.margin (marginInfo a).1 (marginInfo a).2 i
  have cond : c.Conditions := by
    constructor
    · intro x t eq
      exact Subtype.ext (List.inj_on_of_nodup_map r.agents (isMember x) (isMember t) eq)
    · intro u y eq
      exact Subtype.ext (List.inj_on_of_nodup_map good.labels (isMember u) (isMember y)
        ((srcLabel u).symm.trans ((congrArg (fun x : Member old => x.val.label) eq).trans (srcLabel y))))
    · exact fun i x => atPosition_anti valid f.margin i _ (r.base _)
    · intro x t ne
      simpa only [c,p,readOld] using r.strict x.val (isMember x) t.val (isMember t)
        (fun eq => ne (Subtype.ext eq))
    · intro u y
      simpa only [c,p,srcLabel,readNew] using good.envy u.val (isMember u) y.val (isMember y)
    · intro x unused y
      have uf : occupied ys x.val.label = false := by
        simp only [occupied,List.any_eq_false]
        intro z hz eq
        let zz : Member ys := ⟨z,List.mem_toFinset.mpr hz⟩
        apply unused zz
        exact Subtype.ext (List.inj_on_of_nodup_map r.labels (isMember (src zz)) (isMember x)
          ((srcLabel zz).trans (by simpa using eq)))
      have ok := good.free y.val (isMember y) x.val.label
        ((inputs _).mpr ⟨x.val,isMember x,rfl⟩) uf
      simpa only [c,p,srcLabel,readNew,readMargin] using ok
    · intro y
      change p (src y).val.label (child.margin (src y).val.label) ≤ p y.val.label y.val.record
      rw [srcLabel]
      exact Nat.sub_le_sub_right (newM y) _
    · intro x missing
      cases opt : rightmost w log won x.val.label with
      | none =>
        have e : child.margin x.val.label = f.margin x.val.label := by simp [starts,opt]
        simp [c,p,position,e]
      | some h => exact (missing (by simp [c,opt])).elim
    · intro x outsider
      have inactive : hasAgent won x.val.agent = false := by
        by_contra! yes
        obtain ⟨y,hy,e⟩ := (who _).mp (by simpa using yes)
        exact outsider ⟨⟨y,List.mem_toFinset.mpr hy⟩,e⟩
      obtain ⟨e,he,pair,z,hit,cap⟩ := r.marked x.val (isMember x)
      have name := (r.inLog e he z hit).1
      rw [pair] at name
      have can : Eligible log won x.val.label z :=
        ⟨e,he,congrArg Prod.snd pair,hit,by simpa [pair] using inactive⟩
      have existsMark := scan_present.mpr ⟨z,name,can⟩
      cases opt : rightmost w log won x.val.label with
      | none => rw [opt] at existsMark; cases existsMark
      | some h =>
        have facts := scan_facts valid opt
        have bound := (facts.2.2.2.2 z name can x.val.agent).trans (cap x.val.agent)
        have ranks := (index_order valid (r.names x.val (isMember x)) facts.2.1 x.val.agent).mpr bound
        refine ⟨by simp [c,opt],?_⟩
        change p x.val.label x.val.record ≤ p x.val.label (child.margin x.val.label)
        rw [starts,opt]
        exact Nat.sub_le_sub_right ranks _
  obtain ⟨head,mem,eq⟩ := (inputs _).mp allowed
  let x : Member old := ⟨head,List.mem_toFinset.mpr mem⟩
  have unused : ∀ y, c.source y ≠ x := by
    intro y collision
    have same := congrArg (fun t : Member old => t.val.label) collision
    have matchLabel : y.val.label = k := (srcLabel y).symm.trans (same.trans eq)
    have occupied' : occupied ys k = true := List.any_eq_true.mpr ⟨y.val,isMember y,by simpa using matchLabel⟩
    simp [free] at occupied'
  have conclusion := c.free_label_marked cond x unused
  change (rightmost w log won head.label).isSome = true at conclusion
  rw [eq] at conclusion
  exact Option.isSome_iff_exists.mp conclusion

end AzizMackenzie.SubCoreMachine
