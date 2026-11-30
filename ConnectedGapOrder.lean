import ConnectedGaps

namespace AzizMackenzie.ConnectedCuts
open Target Set

theorem apart_of_before {g h : Point × Point} (before : g.2 ≤ h.1) :
    Disjoint (half g) (half h) :=
  disjoint_left.mpr fun z hg hh => not_lt_of_ge ((show z ≤ g.2.val from hg.2).trans before) hh.1

theorem held_bounds {a b : Point} {hs : List (Point × Point)} (good : track b a hs) :
    ∀ h ∈ hs, a ≤ h.1 ∧ h.1 ≤ h.2 ∧ h.2 ≤ b := by
  induction hs generalizing a with
  | nil => simp
  | cons h hs ih =>
    obtain ⟨lower,ord,tail⟩ := good
    intro t ht
    rcases List.mem_cons.mp ht with rfl | inside
    · exact ⟨lower,ord,(endpoints tail).1⟩
    · obtain ⟨start,inc,ends⟩ := ih tail t inside
      exact ⟨(lower.trans ord).trans start,inc,ends⟩

theorem gaps_apart {a b : Point} {hs : List (Point × Point)} (good : track b a hs) :
    (gaps b a hs).Pairwise (fun g h => Disjoint (half g) (half h)) ∧
    ∀ g ∈ gaps b a hs, ∀ h ∈ hs, Disjoint (half g) (half h) := by
  induction hs generalizing a with
  | nil => simp [gaps]
  | cons h hs ih =>
    obtain ⟨lower,ord,tail⟩ := good
    obtain ⟨pairs,old⟩ := ih tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,pairs⟩,?_⟩
    · intro g hg
      exact apart_of_before (ord.trans ((endpoints tail).2 g hg).1)
    · intro g hg t ht
      rcases List.mem_cons.mp hg with rfl|hg <;> rcases List.mem_cons.mp ht with rfl|ht
      · exact apart_of_before le_rfl
      · exact apart_of_before (ord.trans ((held_bounds tail t ht).1))
      · exact (apart_of_before ((endpoints tail).2 g hg).1).symm
      · exact old g hg t ht

end AzizMackenzie.ConnectedCuts

