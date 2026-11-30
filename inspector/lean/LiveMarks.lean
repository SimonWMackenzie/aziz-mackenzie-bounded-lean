import Ownership
import Trimming
import Mathlib.Data.List.Lex

/-! # Live comparisons under any finite sequence of symbolic refinements

These operations act on the records already in existence. Inserting the value
of a *new* record is handled by Trimming.exact_trim. Once a record is created,
start the history below at its creation time. Stored benchmark scalars gain
zero at every later refinement.
-/
namespace AzizMackenzie.LiveMarks

variable {A R V : Type*}

/-- A trim records its trimmer and any old entry bumped off the target.
A simultaneous ownership refinement records the participants and their matching. -/
inductive Event (A R : Type*) where
  | trim (who : A) (hit : Option R)
  | holders (active : A → Prop) (owner : R → Option A)

noncomputable def Event.coeff (e : Event A R) (i : A) (r : R) : ℚ := by
  classical
  exact match e with
    | .trim j hit => if j = i ∧ hit = some r then 1 else 0
    | .holders active owner => Ownership.coordinate active owner i r

/-- When the interested agent trims a *different* record his existing marks are
protected too. Descendant calls protect an outsider because they never put him
in a holder refinement or request a trim from him. -/
def Event.untouched (e : Event A R) (i : A) (r : R) : Prop :=
  match e with
  | .trim j hit => ¬ (j = i ∧ hit = some r)
  | .holders active _ => ¬ active i

theorem Event.zero_of_untouched {e : Event A R} {i : A} {r : R}
    (h : e.untouched i r) : e.coeff i r = 0 := by
  classical
  cases e with
  | trim j hit => exact if_neg h
  | holders active owner =>
    change ¬ active i at h
    simp [Event.coeff, Ownership.coordinate, h]

/-- Append the coordinates of a finite chronological history, from most to
least significant. All old quantities have the same number of new coordinates. -/
noncomputable def record (es : List (Event A R)) (v : A → R → V) (i : A) (r : R) :
    V ×ₗ List ℚ := toLex (v i r, es.map (fun e => e.coeff i r))

def scalar (es : List (Event A R)) (b : V) : V ×ₗ List ℚ :=
  toLex (b, es.map (fun _ => (0 : ℚ)))

theorem length_record (es : List (Event A R)) (v : A → R → V) (i : A) (r : R) :
    (ofLex (record es v i r)).2.length = es.length := by simp [record]

/-- Projecting out the new coordinates recovers every old value exactly. -/
theorem project_record (es : List (Event A R)) (v : A → R → V) (i : A) (r : R) :
    (ofLex (record es v i r)).1 = v i r := rfl

/-- The same theorem applies with the entire earlier symbolic vector as V.
Thus refinements preserve any already-strict comparison, including a comparison
between physically coincident marks. -/
theorem strict_records [Preorder V] (es : List (Event A R)) (v : A → R → V)
    {i : A} {p q : R} (h : v i p < v i q) :
    record es v i p < record es v i q :=
  Ownership.old_strict_persists h _ _

theorem live_exact (es : List (Event A R)) {v : A → R → V} {i : A} {r : R} {b : V}
    (atMark : v i r = b) (safe : ∀ e ∈ es, e.untouched i r) :
    record es v i r = scalar es b := by
  have he : es.map (fun e => e.coeff i r) = es.map (fun _ => (0 : ℚ)) :=
    List.map_congr_left fun e he => Event.zero_of_untouched (safe e he)
  simp only [record, scalar, atMark, he]

/-- A matching is strictly separated for *every* future history, including
histories in which its participants later acquire new marks or ownership. -/
theorem protected_matching [LinearOrder V] (active : A → Prop) (owner : R → Option A)
    (T : A → R) (v : A → R → V) (b : A → V)
    (owns : ∀ i, active i → owner (T i) = some i)
    (meets : ∀ i, active i → v i (T i) = b i)
    (ef : ∀ h i, active h → active i → v h (T i) ≤ v h (T h)) (es : List (Event A R)) :
    (∀ i, active i → scalar es (Ownership.append (b i) 0) <
      record es (Ownership.refined v active owner) i (T i)) ∧
    (∀ h i, active h → active i → h ≠ i →
      record es (Ownership.refined v active owner) h (T i) < scalar es (Ownership.append (b h) 0)) := by
  obtain ⟨own, other⟩ := Ownership.incoming_separation owner T v b owns meets ef
  exact ⟨fun i hi => Ownership.old_strict_persists (own i hi) _ _,
    fun h i hh hi hne => Ownership.old_strict_persists (other h i hh hi hne) _ _⟩

/-- Given a target in the available range, the single-agent bump from the
manuscript creates an adjacent strict gap. This includes equality with
the full suffix. The injectivity premise holds for the trimmer's strictly
decreasing scores on this label; no condition is needed on other labels. -/
theorem trim_gap [LinearOrder V] (v : A → R → V) (i : A) (b : V)
    (top bot : R) (middle : List R)
    (above : b ≤ v i top) (below : v i bot < b)
    (unique : ∀ x ∈ top :: (middle ++ [bot]), ∀ y ∈ top :: (middle ++ [bot]),
      v i x = v i y → x = y) :
    ∃ hit : Option R,
      (∀ x ∈ top :: (middle ++ [bot]), v i x = b ↔ hit = some x) ∧
      ∃ pre u l post, top :: (middle ++ [bot]) = pre ++ u :: l :: post ∧
        Ownership.append b 0 < Ownership.append (v i u) ((Event.trim i hit).coeff i u) ∧
        Ownership.append (v i l) ((Event.trim i hit).coeff i l) < Ownership.append b 0 := by
  classical
  let xs := top :: (middle ++ [bot])
  have choose : ∃ hit : Option R, ∀ x ∈ xs, v i x = b ↔ hit = some x := by
    by_cases h : ∃ y ∈ xs, v i y = b
    · obtain ⟨y, hy, he⟩ := h
      refine ⟨some y, ?_⟩
      intro x hx
      constructor
      · intro hh
        exact congrArg some (unique y hy x hx (he.trans hh.symm))
      · intro e
        exact Option.some.inj e ▸ he
    · exact ⟨none, fun x hx => ⟨fun eq => (h ⟨x, hx, eq⟩).elim, by simp⟩⟩
  obtain ⟨hit, hc⟩ := choose
  refine ⟨hit, hc, ?_⟩
  let score := fun r => Ownership.append (v i r) ((Event.trim i hit).coeff i r)
  let target := Ownership.append b 0
  have up (r : R) (hm : r ∈ xs) (hr : b ≤ v i r) : target < score r := by
    rcases hr.lt_or_eq with lt | eq
    · exact Ownership.old_strict_persists lt _ _
    · apply Prod.Lex.toLex_lt_toLex.mpr
      exact Or.inr ⟨eq, by simp [Event.coeff, (hc r hm).mp eq.symm]⟩
  have topHigh : target < score top := up top (by simp [xs]) above
  have botLow : score bot < target := Ownership.old_strict_persists below _ _
  apply Trimming.find_gap score target top bot middle topHigh botLow
  intro r hr
  rcases lt_or_ge (v i r) b with lt | ge
  · exact ne_of_lt (Ownership.old_strict_persists lt _ _)
  · exact ne_of_gt (up r (by simp [xs, hr]) ge)

section CanonicalDimensions

/-- The physical value and the actual nested secondary space used by the
record implementation. The index counts fresh coordinates after the initial one. -/
abbrev Value (d : ℕ) := ℝ ×ₗ Trimming.Secondary d

def appendValue {d : ℕ} (x : Value d) (q : ℚ) : Value (d+1) :=
  toLex ((ofLex x).1, toLex ((ofLex x).2,q))

theorem appendValue_strict {d : ℕ} {x y : Value d} (h : x < y) (p q : ℚ) :
    appendValue x p < appendValue y q := by
  apply Prod.Lex.lt_iff.mpr
  rcases Prod.Lex.lt_iff.mp h with firstLt | ⟨he, tailLt⟩
  · exact Or.inl firstLt
  · exact Or.inr ⟨he, Prod.Lex.toLex_lt_toLex.mpr (.inl tailLt)⟩

/-- Append exactly k lower coordinates, retaining their chronological order. -/
def grow {d : ℕ} (x : Value d) : (k : ℕ) → (Fin k → ℚ) → Value (d+k)
  | 0, _ => x
  | k+1, c => appendValue (grow x k (fun j => c j.castSucc)) (c (Fin.last k))

def pad {d : ℕ} (x : Value d) (k : ℕ) : Value (d+k) := grow x k (fun _ => 0)

/-- Erase only the last coordinate, retaining every earlier infinitesimal. -/
def forgetLast {d : ℕ} (x : Value (d+1)) : Value d :=
  toLex ((ofLex x).1, (ofLex (ofLex x).2).1)

def truncate {d : ℕ} : (k : ℕ) → Value (d+k) → Value d
  | 0, x => x
  | k+1, x => truncate k (forgetLast x)

theorem truncate_grow {d : ℕ} (x : Value d) (k : ℕ) (a : Fin k → ℚ) :
    truncate k (grow x k a) = x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

theorem grow_strict {d : ℕ} {x y : Value d} (h : x < y)
    (k : ℕ) (a b : Fin k → ℚ) : grow x k a < grow y k b := by
  induction k with
  | zero => exact h
  | succ k ih => exact appendValue_strict (ih _ _) _ _

theorem grow_primary {d : ℕ} (x : Value d) (k : ℕ) (a : Fin k → ℚ) :
    (ofLex (grow x k a)).1 = (ofLex x).1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih _

/-- This form has the exact dependent output type expected by the mutable
record table after the event sequence. -/
noncomputable def replay {d : ℕ} (es : List (Event A R))
    (v : A → R → Value d) (i : A) (r : R) : Value (d + es.length) :=
  grow (v i r) es.length (fun j => (es.get j).coeff i r)

theorem replay_safe {d : ℕ} (es : List (Event A R)) {v : A → R → Value d}
    {i : A} {r : R} {b : Value d} (atMark : v i r = b)
    (safe : ∀ e ∈ es, e.untouched i r) : replay es v i r = pad b es.length := by
  have coeffZero : (fun j : Fin es.length => (es.get j).coeff i r) = (fun _ => 0) := by
    funext j
    exact Event.zero_of_untouched (safe _ (List.get_mem es j))
  simp only [replay, coeffZero, pad, atMark]

theorem pad_strict {d : ℕ} (k : ℕ) {x y : Value d} (h : x < y) : pad x k < pad y k :=
  grow_strict h k _ _

theorem pad_monotone {d : ℕ} (k : ℕ) : Monotone (fun x : Value d => pad x k) :=
  (fun _ _ h => h.lt_or_eq.elim (fun hlt => (pad_strict k hlt).le) (fun he => he ▸ le_rfl))

/-- The saved favorite of an agent waiting to be processed remains a
favorite while all old available whole entries are untouched for that agent. -/
theorem favorite_now {d : ℕ} (es : List (Event A R)) (v : A → R → Value d)
    (i : A) (inputs : List R) (best : R) (isInput : best ∈ inputs)
    (fav : ∀ r ∈ inputs, v i r ≤ v i best)
    (waiting : ∀ r ∈ inputs, ∀ e ∈ es, e.untouched i r) :
    ∀ r ∈ inputs, replay es v i r ≤ replay es v i best := by
  intro r hr
  rw [replay_safe es rfl (waiting r hr), replay_safe es rfl (waiting best isInput)]
  exact pad_monotone _ (fav r hr)

end CanonicalDimensions

end AzizMackenzie.LiveMarks

