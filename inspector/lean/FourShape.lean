import Mathlib

/-! The contest labels in the four-agent Core. The input consists of the
three noncutters' strict rankings of the four cutter-equal pieces. A
ranking may refine ties in the underlying real values. -/
namespace AzizMackenzie.FourShape
open Finset
abbrev I := Fin 3
abbrev A := Fin 4
variable {S : Type*} [LinearOrder S]

/-- An agent marks a contested piece if it outranks every unmarked one. -/
def Marks (rank : I → A → S) (T : Finset A) (i : I) (a : A) : Prop :=
  ∀ b, b ∉ T → rank i b < rank i a

def Supported (rank : I → A → S) (T : Finset A) (a : A) : Prop :=
  ∃ i j, i ≠ j ∧ Marks rank T i a ∧ Marks rank T j a

/-- If a single piece is contested, either possible winner leaves
the other two noncutters with distinct favorite whole pieces. -/
def SingleWorks (rank : I → A → S) (backup : A → I → A) (a : A) : Prop :=
  ∀ w, Marks rank {a} w a → ∀ i j, i ≠ w → j ≠ w → i ≠ j →
    backup a i ≠ backup a j

/-- For any strict rankings there is an initial allocation of whole
favorites, or a one- or two-piece contest with two trimmers per piece.
If a single contested piece fails, the shared whole favorite of its two
remaining claimants is the second piece to contest. -/
theorem contests_exist (rank : I → A → S) (top : I → A) (backup : A → I → A)
    (topRank : ∀ i b, b ≠ top i → rank i b < rank i (top i))
    (outside : ∀ a i, backup a i ≠ a)
    (nextRank : ∀ a i b, b ≠ a → b ≠ backup a i → rank i b < rank i (backup a i)) :
    Function.Injective top ∨
      (∃ a, Supported rank {a} a ∧ SingleWorks rank backup a) ∨
      (∃ a b, a ≠ b ∧ Supported rank {a,b} a ∧ Supported rank {a,b} b) := by
  classical
  by_cases unique : Function.Injective top
  · exact Or.inl unique
  · right
    unfold Function.Injective at unique
    push Not at unique
    obtain ⟨u,w,eq,uw⟩ := unique
    let a := top u
    have aw : a = top w := eq
    have support (T : Finset A) (ha : a ∈ T) : Supported rank T a := by
      refine ⟨u,w,uw,?_,?_⟩
      · intro b hb
        exact topRank u b (fun h => hb (h.symm ▸ ha))
      · intro b hb
        rw [aw]
        apply topRank
        exact fun h => hb ((h.trans aw.symm).symm ▸ ha)
    by_cases good : SingleWorks rank backup a
    · exact Or.inl ⟨a, support {a} (by simp), good⟩
    · unfold SingleWorks at good
      push Not at good
      obtain ⟨_,_,i,j,_,_,ij,same⟩ := good
      let b := backup a i
      have hb : b ≠ a := outside a i
      refine Or.inr ⟨a,b,hb.symm,support {a,b} (by simp),i,j,ij,?_,?_⟩
      · intro k hk
        simp only [mem_insert, mem_singleton] at hk
        exact nextRank a i k (fun h => hk (Or.inl h)) (fun h => hk (Or.inr h))
      · intro k hk
        simp only [mem_insert, mem_singleton] at hk
        change rank j k < rank j (backup a i)
        rw [same]
        apply nextRank
        · exact fun h => hk (Or.inl h)
        · exact fun h => hk (Or.inr (h.trans same.symm))

/-- Select a greatest member of the finite set of available whole labels. -/
noncomputable def best (val : A → S) (s : Finset A) (ne : s.Nonempty) : A :=
  Classical.choose (s.exists_max_image val ne)

theorem best_mem (val : A → S) (s : Finset A) (ne : s.Nonempty) :
    best val s ne ∈ s := (Classical.choose_spec (s.exists_max_image val ne)).1

theorem best_strict (val : A → S) (inj : Function.Injective val)
    (s : Finset A) (ne : s.Nonempty) {p : A} (hp : p ∈ s) (hn : p ≠ best val s ne) :
    val p < val (best val s ne) :=
  lt_of_le_of_ne ((Classical.choose_spec (s.exists_max_image val ne)).2 p hp)
    (fun h => hn (inj h))

def without (a : A) : Finset A := univ.erase a
theorem without_ne (a : A) : (without a).Nonempty := by
  obtain ⟨x,h⟩ := exists_ne a
  exact ⟨x, mem_erase.mpr ⟨h,mem_univ _⟩⟩

noncomputable def favorite (rank : I → A → S) (i : I) : A :=
  best (rank i) univ univ_nonempty
noncomputable def backup (rank : I → A → S) (a : A) (i : I) : A :=
  best (rank i) (without a) (without_ne a)

inductive Shape
  | direct
  | single (a : A)
  | double (a b : A)
  deriving DecidableEq

def Valid (rank : I → A → S) : Shape → Prop
  | .direct => Function.Injective (favorite rank)
  | .single a => Supported rank {a} a ∧ SingleWorks rank (backup rank) a
  | .double a b => a ≠ b ∧ Supported rank {a,b} a ∧ Supported rank {a,b} b

theorem valid_shape (rank : I → A → S) (inj : ∀ i, Function.Injective (rank i)) :
    ∃ t, Valid rank t := by
  have outside (a : A) (i : I) : backup rank a i ≠ a :=
    (mem_erase.mp (best_mem (rank i) (without a) (without_ne a))).1
  obtain h | ⟨a,h⟩ | ⟨a,b,h⟩ := contests_exist rank (favorite rank) (backup rank)
    (fun i b h => best_strict _ (inj i) _ _ (mem_univ b) h) outside
    (fun a i b h k => best_strict _ (inj i) _ _ (mem_erase.mpr ⟨h,mem_univ b⟩) k)
  · exact ⟨.direct,h⟩
  · exact ⟨.single a,h⟩
  · exact ⟨.double a b,h⟩

def candidates : List Shape :=
  .direct :: ((List.finRange 4).map Shape.single ++
    (List.finRange 4).flatMap (fun a => (List.finRange 4).map (Shape.double a)))

theorem candidates_all (t : Shape) : t ∈ candidates := by
  cases t with
  | direct => simp [candidates]
  | single a => fin_cases a <;> decide
  | double a b => fin_cases a <;> fin_cases b <;> decide

/-- Select the first admissible contest using just the three replied rankings. -/
noncomputable def chooseShape (rank : I → A → S) : Shape := by
  classical
  exact (candidates.find? (fun s => decide (Valid rank s))).getD .direct

theorem chooseShape_ok (rank : I → A → S) (inj : ∀ i, Function.Injective (rank i)) :
    Valid rank (chooseShape rank) := by
  classical
  obtain ⟨s,hs⟩ := valid_shape rank inj
  unfold chooseShape
  cases h : candidates.find? (fun s => decide (Valid rank s)) with
  | none =>
    have bad := (List.find?_eq_none.mp h) s (candidates_all s)
    simp [hs] at bad
  | some t =>
    have good := List.find?_some h
    simpa using good

/-- Preserve the historical branch's effective contest when its stated
choices satisfy the preconditions. The ranking search fills a missing case. -/
noncomputable def retainShape (rank : I → A → S) (printed : Option Shape) : Shape := by
  classical
  exact match printed with
    | none => chooseShape rank
    | some s => if Valid rank s then s else chooseShape rank

theorem retainShape_ok (rank : I → A → S) (inj : ∀ i, Function.Injective (rank i))
    (printed : Option Shape) : Valid rank (retainShape rank printed) := by
  classical
  cases printed with
  | none => exact chooseShape_ok rank inj
  | some s =>
    by_cases valid : Valid rank s
    · simpa [retainShape,valid] using valid
    · simpa [retainShape,valid] using chooseShape_ok rank inj

/-- The pair of initial third-value marks in Algorithm 3. -/
noncomputable def initialMarks (rank : I → A → S) (i : I) : Finset A :=
  {favorite rank i, backup rank (favorite rank i) i}

noncomputable def printedShape (rank : I → A → S) : Option Shape := by
  classical
  let top := favorite rank
  let n := fun p : A => (univ.filter (fun i : I => p ∈ initialMarks rank i)).card
  let contested := (List.finRange 4).filter (fun p => decide (2 ≤ n p))
  -- In the triangle-of-pairs case lines 9–10 keep the two initial favorites.
  -- In the other cases the two or three initial markers identify the labels.
  exact if Function.Injective top then some .direct else if contested.length = 3 then
    match (List.finRange 4).filter (fun p => decide (∃ i, top i = p)) with
    | [a,b] => some (.double a b)
    | _ => none
  else
    match contested with
    | [a] => some (.single a)
    | [a,b] =>
      -- Lines 27–32 omit the case where the same agent made both singletons.
      if ∃ i : I, ∀ p ∈ initialMarks rank i, n p = 1 then none else some (.double a b)
    | _ => none

noncomputable def coreShape (rank : I → A → S) := retainShape rank (printedShape rank)

theorem coreShape_ok (rank : I → A → S) (inj : ∀ i, Function.Injective (rank i)) :
    Valid rank (coreShape rank) := retainShape_ok rank inj _

/-- A contestant trimming to threshold t whose effective mark was not
the rightmost regards the suffix cut at the runner-up's mark as worth at
most t. The runner-up is exactly at threshold, the winner is above it. -/
theorem second_cut {Agent Pos Value : Type*} [Preorder Pos] [LinearOrder Value]
    (v : Agent → Pos → Value) (anti : ∀ i, Antitone (v i))
    (t : Agent → Value) (mark : Agent → Pos) (active : Agent → Prop)
    (w r : Agent) (whole : Pos)
    (rightmost : mark r ≤ mark w) (winning : active w) (runner : active r)
    (exact : ∀ i, active i → v i (mark i) = t i)
    (rank : ∀ i, i ≠ w → active i → mark i ≤ mark r)
    (start : whole ≤ mark r)
    (skipped : ∀ i, ¬ active i → v i whole ≤ t i) :
    t w ≤ v w (mark r) ∧ v r (mark r) = t r ∧
    ∀ i, i ≠ w → v i (mark r) ≤ t i := by
  constructor
  · rw [← exact w winning]
    exact anti w rightmost
  constructor
  · exact exact r runner
  · intro i hi
    by_cases h : active i
    · rw [← exact i h]
      exact anti i (rank i hi h)
    · exact (anti i start).trans (skipped i h)

/-- The rightmost trimmer on two labels chooses her better award and
all other participants value both suffixes at most as highly as their
own awards. All comparisons are the raw physical values. -/
theorem two_awards {I V : Type*} [LinearOrder V]
    (a b own t : I → V) (wa wb : I)
    (floor : ∀ i, t i ≤ own i)
    (first : ∀ i, i ≠ wa → a i ≤ t i)
    (second : ∀ i, i ≠ wb → b i ≤ t i)
    (waOK : a wa ≤ own wa) (wbOK : b wb ≤ own wb) :
    ∀ i, a i ≤ own i ∧ b i ≤ own i := by
  intro i
  constructor
  · by_cases h : i = wa
    · simpa [h] using waOK
    · exact (first i h).trans (floor i)
  · by_cases h : i = wb
    · simpa [h] using wbOK
    · exact (second i h).trans (floor i)

end AzizMackenzie.FourShape

