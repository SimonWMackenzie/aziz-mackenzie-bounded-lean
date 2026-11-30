import Trimming

/-! Deterministic secondary coordinates for a trim at a given physical endpoint.
The physical value comes from a recording evaluation. The remaining coordinates
are fixed by the two adjacent records and use only rational arithmetic. -/

namespace AzizMackenzie.Trimming

private def ratMid (a b : ℚ) : ℚ := (a + b) / 2
private def ratBump (a b : ℚ) : ℚ := a + b

private theorem ratMid_same (a : ℚ) : ratMid a a = a := by unfold ratMid; ring
private theorem ratMid_inner (a b : ℚ) (h : a < b) :
    a < ratMid a b ∧ ratMid a b < b := by unfold ratMid; constructor <;> linarith
private theorem ratBump_inner (a : ℚ) :
    ratBump a (-1) < a ∧ a < ratBump a 1 := by unfold ratBump; constructor <;> linarith

def secZero : (n : ℕ) → Secondary n
  | 0 => (0 : ℚ)
  | n + 1 => toLex (secZero n, (0 : ℚ))

def secMid : (n : ℕ) → Secondary n → Secondary n → Secondary n
  | 0, a, b => ratMid a b
  | n + 1, a, b => toLex (secMid n (ofLex a).1 (ofLex b).1, ((ofLex a).2 + (ofLex b).2) / 2)

def secBump : (n : ℕ) → Secondary n → ℚ → Secondary n
  | 0, a, q => ratBump a q
  | _ + 1, a, q => toLex ((ofLex a).1, (ofLex a).2 + q)

theorem secMid_self (n : ℕ) (a : Secondary n) : secMid n a a = a := by
  induction n with
  | zero => exact ratMid_same a
  | succ n ih =>
    change toLex (secMid n (ofLex a).1 (ofLex a).1, ((ofLex a).2 + (ofLex a).2) / 2) = a
    have h : ((ofLex a).2 + (ofLex a).2) / 2 = (ofLex a).2 := by ring
    rw [ih, h] <;> rfl

theorem secMid_between (n : ℕ) {a b : Secondary n} (ordered : a < b) :
    a < secMid n a b ∧ secMid n a b < b := by
  induction n with
  | zero => exact ratMid_inner a b ordered
  | succ n ih =>
    change (a : Secondary n ×ₗ ℚ) < b at ordered
    rcases Prod.Lex.lt_iff.mp ordered with h | ⟨heq, h⟩
    · obtain ⟨hlo, hhi⟩ := ih h
      exact ⟨Prod.Lex.lt_iff.mpr (Or.inl hlo), Prod.Lex.lt_iff.mpr (Or.inl hhi)⟩
    · have hm : secMid n (ofLex a).1 (ofLex b).1 = (ofLex b).1 := by rw [heq, secMid_self]
      refine ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨heq.trans hm.symm, ?_⟩),
              Prod.Lex.lt_iff.mpr (Or.inr ⟨hm, ?_⟩)⟩
      · change (ofLex a).2 < ((ofLex a).2 + (ofLex b).2) / 2
        linarith
      · change ((ofLex a).2 + (ofLex b).2) / 2 < (ofLex b).2
        linarith

theorem secBump_one (n : ℕ) (a : Secondary n) :
    secBump n a (-1) < a ∧ a < secBump n a 1 := by
  cases n with
  | zero => exact ratBump_inner a
  | succ n =>
    constructor
    · apply Prod.Lex.lt_iff.mpr
      right
      refine ⟨rfl, ?_⟩
      change (ofLex a).2 + (-1) < (ofLex a).2
      linarith
    · apply Prod.Lex.lt_iff.mpr
      right
      refine ⟨rfl, ?_⟩
      change (ofLex a).2 < (ofLex a).2 + 1
      linarith

/-- Componentwise midpoint on a physical plateau; otherwise change only
the final secondary coordinate of a neighbor tied with the new real value. -/
noncomputable def chooseCoordinates {n : ℕ} (L U : ℝ ×ₗ Secondary n) (x : ℝ) : Secondary n :=
  if (ofLex L).1 = x then
    if x = (ofLex U).1 then secMid n (ofLex L).2 (ofLex U).2
    else secBump n (ofLex L).2 1
  else if x = (ofLex U).1 then secBump n (ofLex U).2 (-1)
  else secZero n

theorem chooseCoordinates_between {n : ℕ} {L U : ℝ ×ₗ Secondary n} {x : ℝ}
    (ordered : L < U) (left : (ofLex L).1 ≤ x) (right : x ≤ (ofLex U).1) :
    L < toLex (x, chooseCoordinates L U x) ∧ toLex (x, chooseCoordinates L U x) < U := by
  by_cases hl : (ofLex L).1 = x
  · by_cases hu : x = (ofLex U).1
    · have strict := ((Prod.Lex.lt_iff.mp ordered).resolve_left
          (not_lt_of_ge (hl.trans hu).ge)).2
      obtain ⟨hlo,hhi⟩ := secMid_between n strict
      rw [chooseCoordinates, if_pos hl, if_pos hu]
      exact ⟨Prod.Lex.lt_iff.mpr (.inr ⟨hl, hlo⟩),Prod.Lex.lt_iff.mpr (.inr ⟨hu, hhi⟩)⟩
    · rw [chooseCoordinates, if_pos hl, if_neg hu]
      exact ⟨Prod.Lex.lt_iff.mpr (.inr ⟨hl, (secBump_one n _).2⟩),
        Prod.Lex.lt_iff.mpr (.inl (lt_of_le_of_ne right hu))⟩
  · by_cases hu : x = (ofLex U).1
    · rw [chooseCoordinates, if_neg hl, if_pos hu]
      exact ⟨Prod.Lex.lt_iff.mpr (.inl (lt_of_le_of_ne left hl)),
        Prod.Lex.lt_iff.mpr (.inr ⟨hu, (secBump_one n _).1⟩)⟩
    · rw [chooseCoordinates, if_neg hl, if_neg hu]
      exact ⟨Prod.Lex.lt_iff.mpr (.inl (lt_of_le_of_ne left hl)),
        Prod.Lex.lt_iff.mpr (.inl (lt_of_le_of_ne right hu))⟩

/-- Fill the complete vector on a freshly inserted mark from the observed
physical component values. The trimmer receives the exact numerical target. -/
noncomputable def insertScores {A : Type*} [DecidableEq A] {n : ℕ}
    (i : A) (L U : A → ℝ ×ₗ Secondary n) (mass : A → ℝ)
    (target : ℝ ×ₗ Secondary n) (h : A) : ℝ ×ₗ Secondary n :=
  if h = i then target else toLex (mass h, chooseCoordinates (L h) (U h) (mass h))

theorem insertScores_certified {A : Type*} [DecidableEq A] {n : ℕ}
    (i : A) (L U : A → ℝ ×ₗ Secondary n) (mass : A → ℝ)
    (target : ℝ ×ₗ Secondary n)
    (ord : ∀ h, L h < U h) (physLower : ∀ h, (ofLex (L h)).1 ≤ mass h)
    (physUpper : ∀ h, mass h ≤ (ofLex (U h)).1)
    (cut : mass i = (ofLex target).1) (lo : L i < target) (hi : target < U i) :
    insertScores i L U mass target i = target ∧
    (∀ h, (ofLex (insertScores i L U mass target h)).1 = mass h) ∧
    (∀ h, L h < insertScores i L U mass target h ∧ insertScores i L U mass target h < U h) := by
  refine ⟨by simp [insertScores], ?_, ?_⟩
  · intro h
    by_cases he : h = i
    · subst h
      simpa [insertScores] using cut.symm
    · simp [insertScores, he]
  · intro h
    by_cases he : h = i
    · subst h
      simpa [insertScores] using And.intro lo hi
    · simpa [insertScores, he] using chooseCoordinates_between (ord h) (physLower h) (physUpper h)

end AzizMackenzie.Trimming
