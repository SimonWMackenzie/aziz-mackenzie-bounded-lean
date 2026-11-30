import SubCoreFirst
import SubCoreChanges

namespace AzizMackenzie.SubCoreMachine
open Records
variable {n : ℕ}

theorem select_unique {X Y : Type} [DecidableEq Y] (key : X → Y) {xs : List X}
    (unique : ∀ h ∈ xs, ∀ q ∈ xs, key h = key q → h = q) (h : X) (mem : h ∈ xs) :
    xs.find? (fun x => key x == key h) = some h := by
  cases found : xs.find? (fun x => key x == key h) with
  | none =>
    have impossible := (List.find?_eq_none.mp found) h mem
    simp at impossible
  | some q =>
    have eq : key q = key h := by simpa using List.find?_some found
    rw [unique q (List.mem_of_find?_eq_some found) h mem eq]

theorem holder_lookup {w : World n} {xs : List (Hand n)} (s : Separate w.records)
    (named : ∀ h ∈ xs, h.record ∈ w.records.chain h.label) (labels : (xs.map Hand.label).Nodup)
    {h} (hh : h ∈ xs) : xs.find? (·.record == h.record) = some h := by
  apply select_unique _ _ h hh
  intro u hu v hv same
  apply List.inj_on_of_nodup_map labels hu hv
  have span : v.record ∈ w.records.chain u.label := same ▸ named u hu
  exact s span (named v hv)

theorem has_holder {xs : List (Hand n)} {h} (mem : h ∈ xs) : hasAgent xs h.agent = true :=
  List.any_eq_true.mpr ⟨h,mem,by simp⟩

theorem signed_own {w : World n} {xs : List (Hand n)} (s : Separate w.records)
    (named : ∀ h ∈ xs, h.record ∈ w.records.chain h.label) (labels : (xs.map Hand.label).Nodup)
    {h} (hh : h ∈ xs) :
    (owners w xs).records.score h.agent h.record = liftValue (w.records.score h.agent h.record) 1 := by
  classical
  simp [owners,State.own,State.refine,Ownership.coordinate,holder_lookup s named labels hh,has_holder hh]

theorem signed_rival {w : World n} {xs : List (Hand n)} (s : Separate w.records)
    (named : ∀ h ∈ xs, h.record ∈ w.records.chain h.label) (labels : (xs.map Hand.label).Nodup)
    {h q} (hh : h ∈ xs) (hq : q ∈ xs) (diff : h.agent ≠ q.agent) :
    (owners w xs).records.score h.agent q.record = liftValue (w.records.score h.agent q.record) (-1) := by
  classical
  simp [owners,State.own,State.refine,Ownership.coordinate,holder_lookup s named labels hq,
    has_holder hh,has_holder hq,diff]

theorem child_copies (w : World n) (f : Call n) (players labels : List (Id n)) (log : Log n)
    (xs : List (Hand n)) (agents : (xs.map Hand.agent).Nodup) {h} (hh : h ∈ xs) :
    ((childCall w f players labels log xs).benchmark h.agent).read (w.d+1) =
      liftValue (w.records.score h.agent h.record) 0 := by
  have hit := select_unique Hand.agent (List.inj_on_of_nodup_map agents) h hh
  simp only [childCall,hit]
  rw [Scalar.read_succ _ (le_refl _),Scalar.read_birth]

theorem guard_child (w : World n) (f : Call n) (players labels : List (Id n)) (log : Log n)
    (xs : List (Hand n)) (s : Separate w.records) (named : ∀ h ∈ xs, h.record ∈ w.records.chain h.label)
    (agents : (xs.map Hand.agent).Nodup) (distinct : (xs.map Hand.label).Nodup)
    (envy : ∀ h ∈ xs, ∀ q ∈ xs, w.records.score h.agent q.record ≤ w.records.score h.agent h.record)
    {h} (hh : h ∈ xs) :
    let f' := childCall w f players labels log xs
    let w' := owners w xs
    (f'.benchmark h.agent).read w'.d < w'.records.score h.agent h.record ∧
      ∀ q ∈ xs, h.agent ≠ q.agent → w'.records.score h.agent q.record < (f'.benchmark h.agent).read w'.d := by
  dsimp only
  have copied : ((childCall w f players labels log xs).benchmark h.agent).read (owners w xs).d =
      liftValue (w.records.score h.agent h.record) 0 := child_copies w f players labels log xs agents hh
  rw [signed_own s named distinct hh,copied]
  constructor
  · exact lift_self_lt (by norm_num)
  · intro q hq diff
    rw [signed_rival s named distinct hh hq diff]
    rcases (envy h hh q hq).lt_or_eq with lt | eq
    · exact lift_lt lt _ _
    · rw [eq]
      exact lift_self_lt (by norm_num)

end AzizMackenzie.SubCoreMachine
