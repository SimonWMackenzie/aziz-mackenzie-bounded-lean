import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.Ring.Rat

/-! # The ownership coordinate in Core/SubCore

A value in the old ordered space `V` gains one new rational coordinate.
A tentative matching is encoded by the (partial) owner of each record.
The value update uses no cut positions or oracle answers.
-/
namespace AzizMackenzie.Ownership

variable {Agent Record V : Type*}

/-- Append a least significant coordinate after the *entire* old value. -/
def append (x : V) (q : ℚ) : V ×ₗ ℚ := toLex (x, q)

/-- The same lemma applies if the new component contains an entire finite
tail of later refinements, ordered lexicographically. -/
theorem old_strict_persists {Tail : Type*} [Preorder V] [Preorder Tail]
    {x y : V} (h : x < y) (p q : Tail) :
    (toLex (x, p) : V ×ₗ Tail) < toLex (y, q) :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Forgetting lower priority coordinates preserves weak preference.
Taking the first component to be the physical real value gives projection
of symbolic envy-freeness. -/
theorem project_weak {Tail : Type*} [Preorder V] [Preorder Tail]
    {x y : V ×ₗ Tail} (h : x ≤ y) : (ofLex x).1 ≤ (ofLex y).1 :=
  Prod.Lex.monotone_fst x y h

/-- Simultaneous update for all records and all observing agents. A matched
record gains one unit for its participating owner, loses one for every
other participant, and stays unchanged for all outsiders. -/
noncomputable def coordinate (active : Agent → Prop) (owner : Record → Option Agent)
    (observer : Agent) (r : Record) : ℚ := by
  classical
  exact if active observer then
    match owner r with
    | none => 0
    | some k => if active k then (if observer = k then 1 else -1) else 0
  else 0

noncomputable def refined (v : Agent → Record → V) (active : Agent → Prop)
    (owner : Record → Option Agent) (i : Agent) (r : Record) : V ×ₗ ℚ :=
  append (v i r) (coordinate active owner i r)

/-- A retained mark of a nonparticipant remains exactly equal to its stored
scalar, both gaining a zero coordinate. -/
theorem outsider_mark {active : Agent → Prop} {owner : Record → Option Agent}
    {v : Agent → Record → V} {i : Agent} {r : Record} {b : V}
    (hi : ¬ active i) (h : v i r = b) :
    refined v active owner i r = append b 0 := by
  classical
  simp [refined, coordinate, hi, h]

/-- Unmatched records, including the empty record, also gain zero. -/
theorem unmatched_record {active : Agent → Prop} {owner : Record → Option Agent}
    {v : Agent → Record → V} {r : Record} (hr : owner r = none) (i : Agent) :
    refined v active owner i r = append (v i r) 0 := by
  classical
  by_cases hi : active i <;> simp [refined, coordinate, hr, hi]

/-- For any feasible, envy-free tentative matching with benchmarks copied
from its owners' values, its own records separate the inherited benchmarks
strictly after the coordinate update. -/
theorem incoming_separation [LinearOrder V] {active : Agent → Prop}
    (owner : Record → Option Agent) (T : Agent → Record)
    (v : Agent → Record → V) (b : Agent → V)
    (owns : ∀ i, active i → owner (T i) = some i)
    (meets : ∀ i, active i → v i (T i) = b i)
    (envyFree : ∀ h i, active h → active i → v h (T i) ≤ v h (T h)) :
    (∀ i, active i → append (b i) 0 < refined v active owner i (T i)) ∧
    (∀ h i, active h → active i → h ≠ i →
      refined v active owner h (T i) < append (b h) 0) := by
  classical
  constructor
  · intro i hi
    apply Prod.Lex.toLex_lt_toLex.mpr
    exact Or.inr ⟨(meets i hi).symm, by simp [coordinate, owns i hi, hi]⟩
  · intro h i hh hi hne
    have hle : v h (T i) ≤ b h := (envyFree h i hh hi).trans_eq (meets h hh)
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by simp [coordinate, owns i hi, hh, hi, hne]⟩

/-- In particular, the owner's matching is strictly preferred to every
other matched record whose old value was weakly inferior. -/
theorem strict_tentative [LinearOrder V] {active : Agent → Prop}
    {owner : Record → Option Agent} {v : Agent → Record → V}
    {i : Agent} {x y : Record} (hi : active i)
    (hx : owner x = some i) (hy : owner y ≠ some i) (hold : v i y ≤ v i x) :
    refined v active owner i y < refined v active owner i x := by
  classical
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases hold.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    change coordinate active owner i y < coordinate active owner i x
    cases h : owner y with
    | none => simp [coordinate, hx, h, hi]
    | some k =>
      have hk : i ≠ k := by
        intro hik
        subst k
        exact hy h
      by_cases hactive : active k <;> simp [coordinate, hx, h, hi, hk, hactive]

/-- The mark of an owner with a binding inherited benchmark is strictly
right of the old matched record. A rival marking to a target at least its
own benchmark must mark strictly left of that record. Positions here are
ordered from left to right on the common input piece. -/
theorem marks_straddle [LinearOrder V] {Pos : Type*} [LinearOrder Pos]
    {ownValue rivalValue : Pos → V} (ownAnti : StrictAnti ownValue)
    (rivalAnti : StrictAnti rivalValue) {ownMark rivalMark matched : Pos}
    {ownBench rivalBench : V}
    (ownAtMark : ownValue ownMark = ownBench)
    (ownAbove : ownBench < ownValue matched)
    (rivalBelow : rivalValue matched < rivalBench)
    (rivalAtMark : rivalBench ≤ rivalValue rivalMark) :
    rivalMark < matched ∧ matched < ownMark := by
  constructor
  · apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge (rivalAnti.antitone h)) (rivalBelow.trans_le rivalAtMark)
  · apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge (ownAnti.antitone h)) (ownAtMark.trans_lt ownAbove)

end AzizMackenzie.Ownership
