import SubCoreRoster
import SubCorePhysical

namespace AzizMackenzie.SubCoreMachine
open Records Target SuffixCut
variable {n : ℕ}

noncomputable def assignedTable (cutter k : Id n) (t : Id n → Table n) (r : Reply n) (i : Id n) : Table n :=
  if i = cutter then t k else
    ((r.hands.find? (·.agent == i)).map (fun h => (materialize t r.world h.label h.record).2)).getD []

noncomputable def wasteTable (k : Id n) (t : Id n → Table n) (r : Reply n) (l : Id n) : Table n :=
  match r.hands.find? (·.label == l) with
  | some h => (materialize t r.world l h.record).1
  | none => if l = k then [] else t l

structure Assignment (cutter : Id n) (t : Id n → Table n) (r : Reply n) where
  spare : Id n
  vacant : occupied r.hands spare = false
  found : (List.finRange n).find? (fun l => !occupied r.hands l) = some spare
  key : Id n ≃ Id n
  takeCutter : key cutter = spare
  choose : ∀ i, i ≠ cutter → Hand n
  mem : ∀ i (h : i ≠ cutter), choose i h ∈ r.hands
  owner : ∀ i (h : i ≠ cutter), (choose i h).agent = i
  named : ∀ i (h : i ≠ cutter), key i = (choose i h).label

theorem assign_exists (cutter : Id n) (t : Id n → Table n) (r : Reply n)
    (g : Good r.world (rootRequest cutter) r.hands) (rep : Represents r.hands (rootRequest cutter).agents) :
    Nonempty (Assignment cutter t r) := by
  classical
  have size : (rootRequest cutter).agents.length < (List.finRange n).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨cutter,by simp,by simp⟩
  obtain ⟨l,hl,vacant⟩ := empty_label (List.nodup_finRange n) r.hands (rep.size.trans_lt size)
  have ok : ((List.finRange n).find? (fun l => !occupied r.hands l)).isSome :=
    List.find?_isSome.mpr ⟨l,hl,by simp [vacant]⟩
  obtain ⟨k,found⟩ := Option.isSome_iff_exists.mp ok
  have free : occupied r.hands k = false := by simpa using List.find?_some (p:=fun l => !occupied r.hands l) found
  have take (i : Id n) (hi : i ≠ cutter) : ∃ h ∈ r.hands, h.agent = i := by
    apply List.mem_map.mp
    apply rep.mem_iff.mpr
    simp [rootRequest,hi]
  let choose := fun i hi => Classical.choose (take i hi)
  have member (i) (hi : i ≠ cutter) : choose i hi ∈ r.hands := (Classical.choose_spec (take i hi)).1
  have owner (i) (hi : i ≠ cutter) : (choose i hi).agent = i := (Classical.choose_spec (take i hi)).2
  have notK (i) (hi : i ≠ cutter) : (choose i hi).label ≠ k := by
    intro same
    have yes : occupied r.hands k = true := occupied_iff.mpr (List.mem_map.mpr ⟨_,member i hi,same⟩)
    simp [free] at yes
  let label (i : Id n) := if hi : i = cutter then k else (choose i hi).label
  have inj : Function.Injective label := by
    intro i j eq
    by_cases hi : i = cutter <;> by_cases hj : j = cutter
    · exact hi.trans hj.symm
    · exact (notK j hj (by simpa [label,hi,hj] using eq.symm)).elim
    · exact (notK i hi (by simpa [label,hi,hj] using eq)).elim
    · have labels : (choose i hi).label = (choose j hj).label := by simpa [label,hi,hj] using eq
      have same := List.inj_on_of_nodup_map g.labels (member i hi) (member j hj) labels
      exact (owner i hi).symm.trans ((congrArg Hand.agent same).trans (owner j hj))
  let key := Equiv.ofBijective label ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨⟨k,free,found,key,by simp [key,label],choose,member,owner,fun i hi => by simp [key,label,hi]⟩⟩

noncomputable def Assignment.result {cutter : Id n} {t r} (a : Assignment cutter t r) : PhysicalReply n :=
  ⟨a.spare,assignedTable cutter a.spare t r,(List.finRange n).flatMap (wasteTable a.spare t r),r⟩

theorem Assignment.decoded {cutter : Id n} {t r} (a : Assignment cutter t r) :
    decode cutter t r = some a.result := by
  simp [decode,a.found,Assignment.result]
  exact ⟨rfl,rfl⟩

theorem Assignment.cutter_waste {cutter : Id n} {t r} (a : Assignment cutter t r) :
    wasteTable a.spare t r (a.key cutter) = [] := by
  have none : r.hands.find? (·.label == a.spare) = none := by
    apply List.find?_eq_none.mpr
    intro h hh
    by_contra! eq
    have same : h.label = a.spare := by simpa using eq
    have used := occupied_iff.mpr (List.mem_map.mpr ⟨h,hh,same⟩)
    rw [a.vacant] at used
    contradiction
  simp [a.takeCutter,wasteTable,none]

theorem Assignment.picked {cutter : Id n} {t r} (a : Assignment cutter t r)
    (g : Good r.world (rootRequest cutter) r.hands) (i : Id n) (hi : i ≠ cutter) :
    wasteTable a.spare t r (a.key i) = (materialize t r.world (a.choose i hi).label (a.choose i hi).record).1 ∧
    a.result.assigned i = (materialize t r.world (a.choose i hi).label (a.choose i hi).record).2 := by
  let h := a.choose i hi
  have byLabel := select_unique Hand.label (List.inj_on_of_nodup_map g.labels) h (a.mem i hi)
  have byAgent := select_unique Hand.agent (List.inj_on_of_nodup_map g.agents) h (a.mem i hi)
  rw [a.owner] at byAgent
  dsimp [h] at byLabel byAgent
  simp only [a.named i hi,wasteTable,byLabel,Assignment.result,assignedTable,if_neg hi,byAgent,
    Option.map_some,Option.getD_some,and_self]

end AzizMackenzie.SubCoreMachine

