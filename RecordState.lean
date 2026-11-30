import Trimming
import Ownership

/-! Suffix records indexed by persistent IDs. Each piece has an ordered finite
list of record IDs, and a refinement appends a lower-priority coordinate to
every existing score without changing any ID or physical endpoint. -/
namespace AzizMackenzie.Records

abbrev Value (d : ℕ) := ℝ ×ₗ Trimming.Secondary d

def liftValue {d : ℕ} (x : Value d) (q : ℚ) : Value (d+1) :=
  toLex ((ofLex x).1, toLex ((ofLex x).2, q))

@[simp] theorem lift_real {d : ℕ} (x : Value d) (p : ℚ) :
    (ofLex (liftValue x p)).1 = (ofLex x).1 := rfl

theorem lift_lt {d : ℕ} {x y : Value d} (h : x < y) (p q : ℚ) :
    liftValue x p < liftValue y q := by
  rcases Prod.Lex.lt_iff.mp h with hreal | ⟨heq, hsec⟩
  · exact Prod.Lex.lt_iff.mpr (.inl hreal)
  · apply Prod.Lex.lt_iff.mpr
    refine .inr ⟨heq, ?_⟩
    exact Ownership.old_strict_persists hsec p q

theorem lift_self_lt {d : ℕ} {x : Value d} {p q : ℚ} (h : p < q) :
    liftValue x p < liftValue x q := by
  apply Prod.Lex.lt_iff.mpr
  refine .inr ⟨rfl, ?_⟩
  exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, h⟩)

structure State (A K : Type) (d : ℕ) where
  next : ℕ
  chain : K → List ℕ
  endpoint : ℕ → ℝ
  score : A → ℕ → Value d

variable {A K : Type} {d : ℕ}

/-- An earlier record has a weakly earlier endpoint. Every observer
strictly prefers its larger symbolic suffix. -/
def State.Before (s : State A K d) (u l : ℕ) : Prop :=
  s.endpoint u ≤ s.endpoint l ∧ ∀ a, s.score a l < s.score a u

structure Valid (s : State A K d) (phys : K → A → ℝ → ℝ) : Prop where
  sorted : ∀ k, (s.chain k).Pairwise s.Before
  fresh : ∀ k r, r ∈ s.chain k → r < s.next
  realizes : ∀ k r, r ∈ s.chain k → ∀ a, (ofLex (s.score a r)).1 = phys k a (s.endpoint r)

def State.refine (s : State A K d) (bonus : A → ℕ → ℚ) : State A K (d+1) where
  next := s.next
  chain := s.chain
  endpoint := s.endpoint
  score a r := liftValue (s.score a r) (bonus a r)

theorem Valid.refine {s : State A K d} {phys : K → A → ℝ → ℝ}
    (h : Valid s phys) (bonus : A → ℕ → ℚ) : Valid (s.refine bonus) phys := by
  constructor
  · intro k
    exact (h.sorted k).imp (fun hxy => ⟨hxy.1, fun a => lift_lt (hxy.2 a) _ _⟩)
  · exact h.fresh
  · exact h.realizes

/-- Signed ownership refinement acts on the same stable records in every
list. Unmatched records and observers outside this call receive zero. -/
noncomputable def State.own (s : State A K d) (active : A → Prop) (owner : ℕ → Option A) :
    State A K (d+1) := s.refine (Ownership.coordinate active owner)

theorem Valid.own {s : State A K d} {phys : K → A → ℝ → ℝ}
    (h : Valid s phys) (active : A → Prop) (owner : ℕ → Option A) :
    Valid (s.own active owner) phys := h.refine _

theorem own_outside (s : State A K d) (active : A → Prop) (owner : ℕ → Option A)
    (i : A) (hi : ¬ active i) (r : ℕ) :
    (s.own active owner).score i r = liftValue (s.score i r) 0 := by
  classical
  simp [State.own, State.refine, Ownership.coordinate, hi]

/-- Old benchmark copies gain a zero coordinate, making their strict
separation from the matching an invariant of all further refinements. -/
theorem own_separates (s : State A K d) (active : A → Prop) (owner : ℕ → Option A)
    (T : A → ℕ) (b : A → Value d) (owns : ∀ i, active i → owner (T i) = some i)
    (meets : ∀ i, active i → s.score i (T i) = b i)
    (envy : ∀ h i, active h → active i → s.score h (T i) ≤ s.score h (T h)) :
    (∀ i, active i → liftValue (b i) 0 < (s.own active owner).score i (T i)) ∧
    (∀ h i, active h → active i → h ≠ i →
      (s.own active owner).score h (T i) < liftValue (b h) 0) := by
  classical
  constructor
  · intro i hi
    change liftValue (b i) 0 < liftValue (s.score i (T i)) _
    rw [meets i hi]
    apply lift_self_lt
    simp [Ownership.coordinate, owns i hi, hi]
  · intro h i hh hi hne
    have hle := (envy h i hh hi).trans_eq (meets h hh)
    change liftValue (s.score h (T i)) _ < liftValue (b h) 0
    rcases hle.lt_or_eq with hlt | heq
    · exact lift_lt hlt _ _
    · rw [heq]
      apply lift_self_lt
      simp [Ownership.coordinate, owns i hi, hh, hi, hne]

end AzizMackenzie.Records
