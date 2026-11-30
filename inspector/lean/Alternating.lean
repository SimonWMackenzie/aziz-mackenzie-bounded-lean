import Mathlib.Data.Fintype.EquivFin

/-! # A free contested label has a retained mark

The labels are the contested pieces, in bijection with their old owners.
A position is the index of a suffix in the common finite record list of
its label. Zero denotes the whole input. The ordered value type can be
the lexicographically ordered symbolic values at the current step.
-/

namespace AzizMackenzie

/-- The two matchings and the margins left by the non-winners' trims. -/
structure Contest (Label Winner Agent Value : Type*) where
  owner : Label → Agent
  participant : Winner → Agent
  source : Winner → Label
  oldPos : Label → ℕ
  newPos : Winner → ℕ
  margin : Label → ℕ
  marked : Label → Prop
  value : Agent → Label → ℕ → Value

namespace Contest

variable {Label Winner Agent Value : Type*} [Finite Label] [LinearOrder Value]
variable (c : Contest Label Winner Agent Value)

/-- Local hypotheses at the return of a recursive SubCore call.
The outsider's mark on its formerly held label is at least as far right
as its old assignment, so the available margin is at least that far right. -/
structure Conditions : Prop where
  owner_unique : Function.Injective c.owner
  source_unique : Function.Injective c.source
  suffix_order : ∀ i a, Antitone (c.value i a)
  old_strict : ∀ a b, a ≠ b →
    c.value (c.owner a) b (c.oldPos b) < c.value (c.owner a) a (c.oldPos a)
  new_envy_free : ∀ w u, c.value (c.participant w) (c.source u) (c.newPos u) ≤
    c.value (c.participant w) (c.source w) (c.newPos w)
  free_neat : ∀ a, (∀ u, c.source u ≠ a) → ∀ w,
    c.value (c.participant w) a (c.margin a) ≤
      c.value (c.participant w) (c.source w) (c.newPos w)
  within_margin : ∀ w, c.margin (c.source w) ≤ c.newPos w
  unmarked_margin : ∀ a, ¬ c.marked a → c.margin a ≤ c.oldPos a
  outsider_mark : ∀ a, (¬ ∃ w, c.participant w = c.owner a) →
    c.marked a ∧ c.oldPos a ≤ c.margin a

/-- Every unallocated contested label has a non-winner mark (Claim 8,
first assertion). The proof uses surjectivity of an injective self-map
on a finite set in place of tracing the alternating path. -/
theorem free_label_marked (h : c.Conditions) (a₀ : Label)
    (free : ∀ w, c.source w ≠ a₀) : c.marked a₀ := by
  classical
  by_contra noMark
  -- Improved old owners include ties in the old/new comparison.
  let Improved : Label → Prop := fun a => ∃ w, c.participant w = c.owner a ∧
    c.value (c.owner a) a (c.oldPos a) ≤
      c.value (c.owner a) (c.source w) (c.newPos w)
  have first : Improved a₀ := by
    have hw : ∃ w, c.participant w = c.owner a₀ := by
      by_contra hn
      exact noMark (h.outsider_mark a₀ hn).1
    obtain ⟨w, he⟩ := hw
    refine ⟨w, he, ?_⟩
    have hfree := h.free_neat a₀ free w
    rw [he] at hfree
    exact (h.suffix_order _ _ (h.unmarked_margin a₀ noMark)).trans hfree
  let witness (a : Subtype Improved) : Winner := Classical.choose a.property
  have witness_spec (a : Subtype Improved) :
      c.participant (witness a) = c.owner a.val ∧
      c.value (c.owner a.val) a.val (c.oldPos a.val) ≤
        c.value (c.owner a.val) (c.source (witness a)) (c.newPos (witness a)) :=
    Classical.choose_spec a.property
  have closed (a : Subtype Improved) : Improved (c.source (witness a)) := by
    let w := witness a
    let b := c.source w
    change Improved b
    by_cases hab : a.val = b
    · exact hab ▸ a.property
    have above : c.newPos w < c.oldPos b := by
      by_contra hn
      have mono := h.suffix_order (c.owner a.val) b (le_of_not_gt hn)
      exact (not_lt_of_ge (witness_spec a).2)
        (lt_of_le_of_lt mono (h.old_strict a.val b hab))
    have winner : ∃ u, c.participant u = c.owner b := by
      by_contra hn
      exact (not_le_of_gt above) ((h.outsider_mark b hn).2.trans (h.within_margin w))
    obtain ⟨u, hu⟩ := winner
    refine ⟨u, hu, ?_⟩
    have henvy := h.new_envy_free u w
    rw [hu] at henvy
    exact (h.suffix_order (c.owner b) b above.le).trans henvy
  let nextOwner (a : Subtype Improved) : Subtype Improved :=
    ⟨c.source (witness a), closed a⟩
  have injective : Function.Injective nextOwner := by
    intro a b he
    have hs : c.source (witness a) = c.source (witness b) := congrArg Subtype.val he
    have hw := h.source_unique hs
    exact Subtype.ext (h.owner_unique ((witness_spec a).1.symm.trans
      ((congrArg c.participant hw).trans (witness_spec b).1)))
  obtain ⟨a, he⟩ := (Finite.surjective_of_injective injective) ⟨a₀, first⟩
  exact free (witness a) (congrArg Subtype.val he)

omit [Finite Label] in
/-- The second assertion of Claim 8. When a non-winner takes the free
piece at its rightmost retained mark, the pre-existing winners do not
envy the piece, and the new winner does not envy their suffixes.
The numerical premises are exactly the mark equality and the bounds
provided by the non-winner's trims on the available pieces. -/
theorem admit_rightmost (h : c.Conditions) (a : Label) (free : ∀ w, c.source w ≠ a)
    (i : Agent) (b : Value) (onMark : c.value i a (c.margin a) = b)
    (bounded : ∀ w, c.value i (c.source w) (c.margin (c.source w)) ≤ b) :
    c.value i a (c.margin a) = b ∧
      (∀ w, c.value (c.participant w) a (c.margin a) ≤
        c.value (c.participant w) (c.source w) (c.newPos w)) ∧
      (∀ w, c.value i (c.source w) (c.newPos w) ≤ c.value i a (c.margin a)) := by
  refine ⟨onMark, h.free_neat a free, ?_⟩
  intro w
  rw [onMark]
  exact (h.suffix_order i _ (h.within_margin w)).trans (bounded w)

end Contest
end AzizMackenzie
