import Mathlib.Data.Prod.Lex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Exact symbolic trimming in Section 3.1.1. Values are ordered lexicographically,
with the ordinary real suffix value as first coordinate. A common record order
is a physical endpoint order which is strictly decreasing in value for every
agent. Coincident physical endpoints are allowed. -/

namespace AzizMackenzie.Trimming

/-- The first infinitesimal has a rational coefficient. Each additional
infinitesimal appends a rational coefficient at the least significant end. -/
def Secondary : Nat → Type
  | 0 => ℚ
  | n + 1 => Secondary n ×ₗ ℚ

instance (n : Nat) : LinearOrder (Secondary n) := by
  induction n with
  | zero => exact inferInstanceAs (LinearOrder ℚ)
  | succ n inst =>
    letI : LinearOrder (Secondary n) := inst
    exact inferInstanceAs (LinearOrder (Secondary n ×ₗ ℚ))

instance (n : Nat) : DenselyOrdered (Secondary n) := by
  induction n with
  | zero => exact inferInstanceAs (DenselyOrdered ℚ)
  | succ n inst =>
    letI : DenselyOrdered (Secondary n) := inst
    exact inferInstanceAs (DenselyOrdered (Secondary n ×ₗ ℚ))

instance (n : Nat) : NoMinOrder (Secondary n) := by
  cases n with
  | zero => exact inferInstanceAs (NoMinOrder ℚ)
  | succ n => exact inferInstanceAs (NoMinOrder (Secondary n ×ₗ ℚ))

instance (n : Nat) : NoMaxOrder (Secondary n) := by
  cases n with
  | zero => exact inferInstanceAs (NoMaxOrder ℚ)
  | succ n => exact inferInstanceAs (NoMaxOrder (Secondary n ×ₗ ℚ))

variable {B : Type*} [LinearOrder B] [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B]

/-- When the physical value of an inserted suffix is fixed, some secondary
value puts it strictly between its neighbors. This includes every plateau case. -/
theorem interpolate {L U : ℝ ×ₗ B} (ordered : L < U) {x : ℝ}
    (left : (ofLex L).1 ≤ x) (right : x ≤ (ofLex U).1) :
    ∃ z : B, L < toLex (x, z) ∧ toLex (x, z) < U := by
  by_cases hl : (ofLex L).1 = x
  · by_cases hu : x = (ofLex U).1
    · have below : (ofLex L).2 < (ofLex U).2 :=
        ((Prod.Lex.lt_iff.mp ordered).resolve_left
          (not_lt_of_ge (hl.trans hu).ge)).2
      obtain ⟨z, hz₁, hz₂⟩ := exists_between below
      exact ⟨z, Prod.Lex.lt_iff.mpr (.inr ⟨hl, hz₁⟩),
        Prod.Lex.lt_iff.mpr (.inr ⟨hu, hz₂⟩)⟩
    · obtain ⟨z, hz⟩ := exists_gt (ofLex L).2
      exact ⟨z, Prod.Lex.lt_iff.mpr (.inr ⟨hl, hz⟩),
        Prod.Lex.lt_iff.mpr (.inl (lt_of_le_of_ne right hu))⟩
  · have low : (ofLex L).1 < x := lt_of_le_of_ne left hl
    by_cases hu : x = (ofLex U).1
    · obtain ⟨z, hz⟩ := exists_lt (ofLex U).2
      exact ⟨z, Prod.Lex.lt_iff.mpr (.inl low),
        Prod.Lex.lt_iff.mpr (.inr ⟨hu, hz⟩)⟩
    · exact ⟨(ofLex L).2, Prod.Lex.lt_iff.mpr (.inl low),
        Prod.Lex.lt_iff.mpr (.inl (lt_of_le_of_ne right hu))⟩

/-- A new mark at one common physical endpoint meets the trimmer's complete
symbolic target; every participant's value is strictly between those of the
adjacent records. The queried physical valuation may have plateaus. -/
theorem exact_trim {A : Type*} (i : A) (v : A → ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b)
    (mono : ∀ j, AntitoneOn (v j) (Set.Icc a b))
    (cont : ContinuousOn (v i) (Set.Icc a b))
    (U L : A → ℝ ×ₗ B) (ord : ∀ j, L j < U j)
    (upper : ∀ j, (ofLex (U j)).1 = v j a)
    (lower : ∀ j, (ofLex (L j)).1 = v j b)
    (t : ℝ ×ₗ B) (lt₁ : L i < t) (lt₂ : t < U i) :
    ∃ x ∈ Set.Icc a b, ∃ Q : A → ℝ ×ₗ B,
      Q i = t ∧ (∀ j, (ofLex (Q j)).1 = v j x) ∧
      ∀ j, L j < Q j ∧ Q j < U j := by
  classical
  have hlo : v i b ≤ (ofLex t).1 := by
    rw [← lower i]
    exact Prod.Lex.monotone_fst _ _ lt₁.le
  have hhi : (ofLex t).1 ≤ v i a := by
    rw [← upper i]
    exact Prod.Lex.monotone_fst _ _ lt₂.le
  obtain ⟨x, hx, eqx⟩ := intermediate_value_Icc' hab cont ⟨hlo, hhi⟩
  have vals (j : A) : ∃ z : B, L j < toLex (v j x, z) ∧ toLex (v j x, z) < U j := by
    apply interpolate (ord j)
    · rw [lower]
      exact mono j hx (Set.right_mem_Icc.mpr hab) hx.2
    · rw [upper]
      exact mono j (Set.left_mem_Icc.mpr hab) hx hx.1
  choose z hz using vals
  let Q (j : A) : ℝ ×ₗ B := if j = i then t else toLex (v j x, z j)
  refine ⟨x, hx, Q, by simp [Q], ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [Q] using eqx.symm
    · simp [Q, hj]
  · intro j
    by_cases hj : j = i
    · subst j
      simpa [Q] using And.intro lt₁ lt₂
    · simpa [Q, hj] using hz j

/-- Strictly interior physical targets have strictly interior endpoints, for
every cut reply attaining that target inside the available interval. -/
theorem strictly_interior {f : ℝ → ℝ} {a b x t : ℝ} (hx : x ∈ Set.Icc a b)
    (cut : f x = t) (lo : f b < t) (hi : t < f a) : a < x ∧ x < b := by
  constructor
  · exact lt_of_le_of_ne hx.1 fun h => (ne_of_lt hi) (h ▸ cut.symm)
  · exact lt_of_le_of_ne hx.2 fun h => (ne_of_lt lo) (h ▸ cut)

section Clone

variable {A R V : Type*} [DecidableEq A] [DecidableEq R] [LinearOrder V]

/-- Values of old records after cloning record s for agent i. -/
def oldValue (val : R → A → V) (i : A) (s r : R) (j : A) : V ×ₗ ℚ :=
  toLex (val r j, if r = s ∧ j = i then (1 : ℚ) else 0)

/-- Values of the fresh record inserted just after s. -/
def cloneValue (val : R → A → V) (i : A) (s : R) (j : A) : V ×ₗ ℚ :=
  toLex (val s j, if j = i then (0 : ℚ) else -1)

/-- All old strict comparisons survive. -/
theorem clone_preserves (val : R → A → V) (i : A) (s r r' : R) (j : A)
    (h : val r j < val r' j) : oldValue val i s r j < oldValue val i s r' j :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

/-- The copied record attains exactly the zero-extended benchmark, retains its
old coordinates for every agent, sits strictly below s for every agent, and
lies above every old record that followed s. -/
theorem clone_exact (val : R → A → V) (i : A) (s : R) (t : V) (ht : val s i = t) :
    cloneValue val i s i = toLex (t, (0 : ℚ)) ∧
    (∀ j, (ofLex (cloneValue val i s j)).1 = val s j) ∧
    (∀ j, cloneValue val i s j < oldValue val i s s j) ∧
    (∀ r j, val r j < val s j → oldValue val i s r j < cloneValue val i s j) := by
  refine ⟨by simp [cloneValue, ht], fun _ => rfl, ?_, ?_⟩
  · intro j
    apply Prod.Lex.toLex_lt_toLex.mpr
    right
    refine ⟨rfl, ?_⟩
    by_cases h : j = i <;> simp [h]
  · intro r j h
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)

end Clone

/-- A finite list whose first and last records straddle the target has an
adjacent straddling pair whenever none of its records attains the target. -/
theorem find_gap {T V : Type*} [LinearOrder V] (score : T → V) (t : V)
    (first last : T) (middle : List T) (above : t < score first)
    (below : score last < t) (miss : ∀ r ∈ middle, score r ≠ t) :
    ∃ pre u l post, first :: (middle ++ [last]) = pre ++ u :: l :: post ∧
      t < score u ∧ score l < t := by
  induction middle generalizing first with
  | nil => exact ⟨[], first, last, [], rfl, above, below⟩
  | cons x xs ih =>
    rcases lt_or_gt_of_ne (miss x (by simp)) with h | h
    · exact ⟨[], first, x, xs ++ [last], rfl, above, h⟩
    · obtain ⟨pre, u, l, post, he, hu, hl⟩ :=
        ih x h (fun r hr => miss r (List.mem_cons_of_mem _ hr))
      exact ⟨first :: pre, u, l, post, congrArg (first :: ·) he, hu, hl⟩

/-- Inserting a record between adjacent records preserves the entire order.
Apply this once to the common relation: nondecreasing endpoint *and* strictly
decreasing symbolic value for each agent. -/
theorem insert_between {T : Type*} (rel : T → T → Prop)
    (trans : ∀ {a b c}, rel a b → rel b c → rel a c)
    (pre post : List T) (u q l : T)
    (sorted : (pre ++ u :: l :: post).Pairwise rel) (uq : rel u q) (ql : rel q l) :
    (pre ++ u :: q :: l :: post).Pairwise rel := by
  obtain ⟨hp, htail, hcross⟩ := List.pairwise_append.mp sorted
  obtain ⟨hu, hlst⟩ := List.pairwise_cons.mp htail
  have hq (z : T) (hz : z ∈ l :: post) : rel q z := by
    rcases List.mem_cons.mp hz with rfl | h
    · exact ql
    · exact trans ql ((List.pairwise_cons.mp hlst).1 _ h)
  refine List.pairwise_append.mpr ⟨hp, List.pairwise_cons.mpr ⟨?_,
    List.pairwise_cons.mpr ⟨hq, hlst⟩⟩, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact uq
    · exact hu z h
  · intro y hy z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hcross y hy z (by simp)
    rcases List.mem_cons.mp h with rfl | h
    · exact trans (hcross y hy u (by simp)) uq
    · exact hcross y hy z (List.mem_cons_of_mem _ h)

end AzizMackenzie.Trimming
