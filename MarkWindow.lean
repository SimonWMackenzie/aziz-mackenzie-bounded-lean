import RecordTrim
import RootRecords

/-! An active recursive call names the first available suffix by stable
record ID. Searching the current chain recovers that window, including
after descendants have inserted new records. -/
namespace AzizMackenzie.Records

def seekMargin (margin : ℕ) : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | h :: t => if h = margin then some ([], t)
    else (seekMargin margin t).map fun (pre, rest) => (h :: pre, rest)

/-- Search finds the first occurrence of the margin and retains the terminal
empty record on its right. This lemma needs no uniqueness assumption. -/
theorem seek_before_last (margin last : ℕ) (init : List ℕ) (hm : margin ∈ init) :
    ∃ hidden mid, seekMargin margin (init ++ [last]) = some (hidden, mid ++ [last]) ∧
      init = hidden ++ margin :: mid := by
  induction init with
  | nil => simp at hm
  | cons h t ih =>
    by_cases eq : h = margin
    · subst h
      exact ⟨[], t, by simp [seekMargin], rfl⟩
    · obtain ⟨pre, mid, hseek, hparts⟩ :=
        ih ((List.mem_cons.mp hm).resolve_left (Ne.symm eq))
      refine ⟨h :: pre, mid, ?_, ?_⟩
      · simp [seekMargin, eq, hseek]
      · exact congrArg (h :: ·) hparts

variable {A K : Type} [DecidableEq A] [DecidableEq K] {d : ℕ}

/-- Perform one mark starting from its actual current margin. The trimmer
only names a label, a record ID, and the target. -/
noncomputable def markFrom (s : State A K d) (k : K) (i : A) (b : Value d)
    (margin : ℕ) (cut : ℝ → ℝ → ℝ) (readSuffix : A → ℝ → ℝ) :
    Option (State A K (d+1)) :=
  (seekMargin margin (s.chain k)).bind fun (pre, rest) =>
    mark s k i b pre margin rest cut readSuffix

/-- A positive affordable mark always succeeds. The hypotheses about the
chain identify the existing terminal empty entry and occurrence of the
caller's margin, without preselecting a hidden prefix or adjacent pair. -/
theorem markFrom_certified {s : State A K d} (k : K) (i : A) (b : Value d)
    (margin last : ℕ) (init : List ℕ) (hchain : s.chain k = init ++ [last])
    (hm : margin ∈ s.chain k) (affords : b ≤ s.score i margin)
    (positive : s.score i last < b) (phys : K → A → ℝ → ℝ) (valid : Valid s phys)
    (mono : ∀ j, Antitone (phys k j)) (cut : ℝ → ℝ → ℝ)
    (legal : ∀ a z t, a ≤ z → phys k i z < t → t < phys k i a →
      cut a (phys k i a - t) ∈ Set.Icc a z ∧ phys k i (cut a (phys k i a - t)) = t) :
    ∃ result, markFrom s k i b margin cut (phys k) = some result ∧
      Valid result phys ∧ result.next = s.next+1 ∧
      result.score i s.next = liftValue b 0 ∧ s.next ∈ result.chain k := by
  have neq : margin ≠ last := by
    intro e
    subst margin
    exact (not_lt_of_ge affords) positive
  have mem : margin ∈ init := by
    rw [hchain] at hm
    simpa [neq] using hm
  obtain ⟨hidden, mid, hseek, hparts⟩ := seek_before_last margin last init mem
  have parts : s.chain k = hidden ++ margin :: (mid ++ [last]) := by
    rw [hchain, hparts, List.append_assoc] <;> rfl
  obtain ⟨result, hmark, rest⟩ := mark_certified k i b hidden margin mid last parts
    affords positive phys valid mono cut legal
  exact ⟨result, by simpa [markFrom, hchain, hseek] using hmark, rest⟩

/-- Any successful search exposes an actual split of the original list. -/
theorem seek_shape (m : ℕ) (xs : List ℕ) :
    ∀ pre rest, seekMargin m xs = some (pre, rest) → xs = pre ++ m :: rest := by
  induction xs with
  | nil => simp [seekMargin]
  | cons a xs ih =>
    intro pre rest h
    by_cases h₁ : a = m
    · subst a
      simp [seekMargin] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    · cases hs : seekMargin m xs with
      | none => simp [seekMargin, h₁, hs] at h
      | some out =>
        obtain ⟨p, r⟩ := out
        simp [seekMargin, h₁, hs] at h
        rcases h with ⟨rfl,rfl⟩
        exact congrArg (a :: ·) (ih p r hs)

/-- Every output of the score scan names two adjacent records, even
without assumptions on the scores of its argument. -/
theorem gap_shape {T V : Type} [LinearOrder V] (score : T → V) (t : V)
    (head : T) (xs : List T) : ∀ pre u l post,
    GapScan.locate score t head xs = some (pre, u, l, post) →
    head :: xs = pre ++ u :: l :: post := by
  induction xs generalizing head with
  | nil => simp [GapScan.locate]
  | cons a xs ih =>
    intro pre u l post h
    by_cases hlt : score a < t
    · simp [GapScan.locate, hlt] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · cases hs : GapScan.locate score t a xs with
      | none => simp [GapScan.locate, hlt, hs] at h
      | some out =>
        obtain ⟨p, u', l', r⟩ := out
        simp [GapScan.locate, hlt, hs] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        exact congrArg (head :: ·) (ih a p u' l' r hs)

/-- A successful concrete mark refines the indicated scores and inserts
the new record strictly between two adjacent entries of its own chain. -/
theorem markFrom_located {s : State A K d} {k : K} {i : A} {b : Value d}
    {margin : ℕ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    {result : State A K (d+1)}
    (h : markFrom s k i b margin cut readSuffix = some result) :
    ∃ pre u l post x Q, s.chain k = pre ++ u :: l :: post ∧
      result = insert (trimLift s k i b) k pre u l post x Q ∧ margin ∈ pre ++ [u] := by
  let t := trimLift s k i b
  cases hw : seekMargin margin (s.chain k) with
  | none => simp [markFrom, hw] at h
  | some window =>
    obtain ⟨hidden, rest⟩ := window
    have orig := seek_shape margin (s.chain k) hidden rest hw
    cases hg : GapScan.locate (t.score i) (liftValue b 0) margin rest with
    | none =>
      change GapScan.locate ((trimLift s k i b).score i) (liftValue b 0) margin rest = none at hg
      simp [markFrom, hw, mark, hg] at h
    | some found =>
      obtain ⟨pre, u, l, post⟩ := found
      have adj := gap_shape (t.score i) (liftValue b 0) margin rest pre u l post hg
      let x := pick (t.endpoint u) (t.endpoint l) (ofLex (t.score i u)).1
        (ofLex (t.score i l)).1 (ofLex (liftValue b 0)).1 cut
      let Q := Trimming.insertScores i (fun j => t.score j l) (fun j => t.score j u)
        (fun j => readSuffix j x) (liftValue b 0)
      refine ⟨hidden ++ pre, u, l, post, x, Q, ?_, ?_, ?_⟩
      · rw [orig, adj, List.append_assoc]
      · change GapScan.locate ((trimLift s k i b).score i) (liftValue b 0) margin rest = _ at hg
        simpa [markFrom, hw, mark, hg, x, Q, t] using h.symm
      · have starts : margin ∈ pre ++ [u] := by
          cases pre with
          | nil =>
            have e : margin = u := (List.cons.inj adj).1
            simp [e]
          | cons z zs =>
            have e : margin = z := (List.cons.inj adj).1
            simp [e]
        simpa only [List.append_assoc] using (List.mem_append_right hidden starts)

theorem markFrom_shape {s : State A K d} {k : K} {i : A} {b : Value d}
    {margin : ℕ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    {result : State A K (d+1)}
    (h : markFrom s k i b margin cut readSuffix = some result) :
    ∃ pre u l post x Q, s.chain k = pre ++ u :: l :: post ∧
      result = insert (trimLift s k i b) k pre u l post x Q := by
  obtain ⟨p,u,l,t,x,Q,orig,newState,_⟩ := markFrom_located h
  exact ⟨p,u,l,t,x,Q,orig,newState⟩

/-- The position of the new mark is strictly to the right of the current
margin in the common record order, even when their endpoints coincide. -/
theorem markFrom_after {s : State A K d} {k : K} {i : A} {b : Value d}
    {margin : ℕ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    {result : State A K (d+1)}
    (h : markFrom s k i b margin cut readSuffix = some result) :
    ∃ pre post, result.chain k = pre ++ s.next :: post ∧ margin ∈ pre := by
  obtain ⟨p,u,l,t,x,Q,_,rfl,hm⟩ := markFrom_located h
  refine ⟨p ++ [u], l :: t, ?_, hm⟩
  rw [insert_chain_here, List.append_assoc] <;> rfl

/-- No successful mark changes the identity of the terminal empty record,
even on the chain to which the new entry is added. -/
theorem markFrom_last {s : State A K d} {k : K} {i : A} {b : Value d}
    {margin : ℕ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    {result : State A K (d+1)}
    (h : markFrom s k i b margin cut readSuffix = some result) (j : K) :
    (result.chain j).getLast? = (s.chain j).getLast? := by
  obtain ⟨pre,u,l,post,x,Q,parts,rfl⟩ := markFrom_shape h
  by_cases hj : j = k
  · subst j
    simp only [insert_chain_here, parts, List.getLast?_append, List.getLast?_cons_cons]
  · rw [insert_chain_else hj]
    rfl

theorem markFrom_separate {s : State A K d} {k : K} {i : A} {b : Value d}
    {margin : ℕ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    {result : State A K (d+1)} {phys : K → A → ℝ → ℝ}
    (h : markFrom s k i b margin cut readSuffix = some result)
    (unambiguous : Separate s) (valid : Valid s phys) : Separate result := by
  obtain ⟨pre,u,l,post,x,Q,parts,rfl⟩ := markFrom_shape h
  exact Separate.insert (unambiguous.refine _) (valid.refine _) parts x Q

theorem markFrom_membership {s : State A K d} {k : K} {i : A} {b : Value d}
    {margin : ℕ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    {result : State A K (d+1)}
    (h : markFrom s k i b margin cut readSuffix = some result) (j : K) (r : ℕ) :
    r ∈ result.chain j ↔ r ∈ s.chain j ∨ (r = s.next ∧ j = k) := by
  obtain ⟨pre,u,l,post,x,Q,parts,rfl⟩ := markFrom_shape h
  by_cases hj : j = k
  · subst j
    have ht : (trimLift s k i b).chain k = pre ++ u :: l :: post := parts
    rw [mem_inserted ht]
    change (r = s.next ∨ r ∈ s.chain k) ↔ _
    tauto
  · rw [insert_chain_else hj]
    change r ∈ s.chain j ↔ _
    simp [hj]

theorem markFrom_old_score {s : State A K d} {k : K} {i : A} {b : Value d}
    {margin : ℕ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    {result : State A K (d+1)}
    (h : markFrom s k i b margin cut readSuffix = some result) (a : A) {r : ℕ}
    (hr : r < s.next) : result.score a r = (trimLift s k i b).score a r := by
  obtain ⟨pre,u,l,post,x,Q,_,rfl⟩ := markFrom_shape h
  exact insert_score_old a hr

end AzizMackenzie.Records
