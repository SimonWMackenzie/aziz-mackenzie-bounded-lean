import RecordState
import GapScan

/-! Clearing an exact target by appending one smaller infinitesimal lets the
same adjacency scan handle physical endpoint coincidences and interior cuts. -/

namespace AzizMackenzie.Records

variable {A K : Type} {d : ℕ}

noncomputable def trimBonus (s : State A K d) (k : K) (i : A) (b : Value d)
    (a : A) (r : ℕ) : ℚ := by
  classical
  exact if a = i ∧ r ∈ s.chain k ∧ s.score i r = b then 1 else 0

noncomputable def trimLift (s : State A K d) (k : K) (i : A) (b : Value d) :
    State A K (d+1) := s.refine (trimBonus s k i b)

/-- An exact existing score on the label lifts strictly above the stored
target. In a valid list, the strict order ensures at most one such record. -/
theorem lift_above_target (s : State A K d) (k : K) (i : A) (b : Value d) (r : ℕ)
    (hr : r ∈ s.chain k) (h : b ≤ s.score i r) :
    liftValue b 0 < (trimLift s k i b).score i r := by
  classical
  change liftValue b 0 < liftValue (s.score i r) (trimBonus s k i b i r)
  rcases h.lt_or_eq with hlt | heq
  · exact lift_lt hlt _ _
  · rw [show trimBonus s k i b i r = 1 by simp [trimBonus, hr, heq.symm], ← heq]
    exact lift_self_lt (by norm_num)

theorem lift_misses (s : State A K d) (k : K) (i : A) (b : Value d) (r : ℕ)
    (hr : r ∈ s.chain k) : (trimLift s k i b).score i r ≠ liftValue b 0 := by
  rcases lt_or_ge (s.score i r) b with h | h
  · exact (lift_lt h _ _).ne
  · exact (lift_above_target s k i b r hr h).ne'

/-- Other observers and the requester's marks on every ID outside the
current label are extended by zero. -/
theorem trimLift_untouched (s : State A K d) (k : K) (i : A) (b : Value d) (a : A)
    (r : ℕ) (off : a ≠ i ∨ r ∉ s.chain k) :
    (trimLift s k i b).score a r = liftValue (s.score a r) 0 := by
  classical
  rcases off with h | h <;> simp [trimLift, State.refine, trimBonus, h]

/-- The deterministic scan succeeds directly from the available whole
piece's weak upper bound. An older prefix may remain stored in the list. -/
theorem scan_lift (s : State A K d) (k : K) (i : A) (b : Value d)
    (hidden : List ℕ) (head : ℕ) (mid : List ℕ) (last : ℕ)
    (chain : s.chain k = hidden ++ head :: (mid ++ [last]))
    (above : b ≤ s.score i head) (below : s.score i last < b) :
    ∃ pre u l post,
      GapScan.locate ((trimLift s k i b).score i) (liftValue b 0) head (mid ++ [last]) =
        some (pre, u, l, post) ∧
      head :: (mid ++ [last]) = pre ++ u :: l :: post ∧
      liftValue b 0 < (trimLift s k i b).score i u ∧
      (trimLift s k i b).score i l < liftValue b 0 := by
  apply GapScan.locate_success
  · apply lift_above_target s k i b head _ above
    rw [chain]
    simp
  · exact lift_lt below _ _
  · intro r hr
    apply lift_misses
    rw [chain]
    simp [hr]

end AzizMackenzie.Records

