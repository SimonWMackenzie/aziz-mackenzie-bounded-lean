import SubCoreSigned

namespace AzizMackenzie.SubCoreMachine
variable {n : ℕ}

theorem occupied_iff {xs : List (Hand n)} {l} : occupied xs l = true ↔ l ∈ xs.map Hand.label := by
  simp [occupied,List.mem_map]

theorem holder_iff {xs : List (Hand n)} {i} : hasAgent xs i = true ↔ i ∈ xs.map Hand.agent := by
  simp [hasAgent,List.mem_map]

def Represents (xs : List (Hand n)) (agents : List (Id n)) : Prop :=
  (xs.map Hand.agent).Perm agents

theorem Represents.size {xs : List (Hand n)} {agents} (rep : Represents xs agents) :
    xs.length = agents.length := by simpa using rep.length_eq

theorem Represents.member {xs : List (Hand n)} {agents} (rep : Represents xs agents) (i : Id n) :
    hasAgent xs i = true ↔ i ∈ agents := holder_iff.trans rep.mem_iff

theorem Represents.extend {xs : List (Hand n)} {agents} (rep : Represents xs agents) (h : Hand n) :
    Represents (h::xs) (agents ++ [h.agent]) := by
  apply (rep.cons _).trans
  simpa using (List.perm_middle (l₁:=agents) (l₂:=[]) (a:=h.agent)).symm

theorem empty_label {labels : List (Id n)} (unique : labels.Nodup) (xs : List (Hand n))
    (room : xs.length < labels.length) :
    ∃ k ∈ labels, occupied xs k = false := by
  classical
  by_contra! full
  have sub : labels.toFinset ⊆ (xs.map Hand.label).toFinset := by
    intro k inside
    apply List.mem_toFinset.mpr
    exact occupied_iff.mp (by simpa using full k (List.mem_toFinset.mp inside))
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le (xs.map Hand.label))
  rw [List.toFinset_card_of_nodup unique,List.length_map] at bound
  exact (Nat.not_lt_of_ge bound) room

theorem child_roster {w : World n} {f : Call n} {players labels log won}
    (each : ∀ x ∈ won, x.agent ∈ players) {ys}
    (out : Represents ys (childCall w f players labels log won).agents) (i : Id n) :
    hasAgent won i = true ↔ ∃ y ∈ ys, y.agent = i := by
  have h : i ∈ (childCall w f players labels log won).agents ↔ hasAgent won i = true := by
    change i ∈ players.filter (hasAgent won) ↔ _
    rw [List.mem_filter]
    refine ⟨And.right,fun yes => ⟨?_,yes⟩⟩
    obtain ⟨x,hx,e⟩ := List.mem_map.mp (holder_iff.mp yes)
    exact e ▸ each x hx
  rw [←h,←out.member i,holder_iff,List.mem_map]

theorem child_size {players : List (Id n)} (nd : players.Nodup) {won : List (Hand n)}
    (da : (won.map Hand.agent).Nodup) (each : ∀ x ∈ won, x.agent ∈ players) :
    (players.filter (hasAgent won)).length = won.length := by
  have same : (players.filter (hasAgent won)).toFinset = (won.map Hand.agent).toFinset := by
    ext i
    simp only [List.mem_toFinset,List.mem_filter,holder_iff]
    exact ⟨And.right,fun h => ⟨by
      obtain ⟨x,hx,e⟩ := List.mem_map.mp h
      exact e ▸ each x hx,h⟩⟩
  have eq := congrArg Finset.card same
  change (players.filter (hasAgent won)).toFinset.card = (won.map Hand.agent).toFinset.card at eq
  rw [List.toFinset_card_of_nodup (nd.filter _),List.toFinset_card_of_nodup da,List.length_map] at eq
  exact eq

end AzizMackenzie.SubCoreMachine
