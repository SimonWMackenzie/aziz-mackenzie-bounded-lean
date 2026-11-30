import RecordTrim
import CompileTrim

/-! Compose one symbolic mark with a physical Robertson--Webb continuation.
The physical subroutine is used only strictly between two successive
records. Endpoints, including all valuations there, come from the cache. -/

namespace AzizMackenzie.RecordTree

open Target Records

variable {n budget queries d : ℕ} {K : Type} [DecidableEq K]

private def pad (m : ℕ) (x : Program n budget) : Program n (budget+m) :=
  cast (congrArg (Program n) (Nat.add_comm m budget)) (CompileTrim.liftBy m x)

private theorem transport_ok (p : Profile n) {a b : ℕ} (h : a = b) (s : Program n a) :
    Verified p s → Verified p (cast (congrArg (Program n) h) s) := by
  cases h
  exact id

private theorem pad_ok (p : Profile n) (m : ℕ) (s : Program n budget) :
    Verified p s → Verified p (pad m s) := fun h =>
  transport_ok p (Nat.add_comm m budget) _ (CompileTrim.liftBy_ok p m s h)

/-- A gap reader takes its neighboring record identifiers, physical endpoints,
and the required full suffix value. It returns a new endpoint
and all agents' full suffix values at that endpoint. -/
abbrev Reader (n budget queries : ℕ) :=
  ℕ → ℕ → ℝ → ℝ → ℝ →
    (ℝ → (Fin n → ℝ) → Program n budget) → Program n (budget+queries)

private noncomputable def splice (t : State (Fin n) K (d+1)) (k : K) (i : Fin n)
    (target : Value (d+1)) (pre : List ℕ) (u l : ℕ) (post : List ℕ)
    (x : ℝ) (observed : Fin n → ℝ) : State (Fin n) K (d+1) :=
  Records.insert t k pre u l post x
    (Trimming.insertScores i (fun j => t.score j l) (fun j => t.score j u) observed target)

/-- Cached or interior realization of the single SubCore mark. The fallback
applies only to malformed lists, which the correctness theorem rules out. -/
noncomputable def markTree (s : State (Fin n) K d) (k : K) (i : Fin n) (b : Value d)
    (hidden : List ℕ) (head : ℕ) (tail : List ℕ) (readGap : Reader n budget queries)
    (next : State (Fin n) K (d+1) → Program n budget) : Program n (budget+queries) :=
  let t := trimLift s k i b
  let target := liftValue b 0
  match GapScan.locate (t.score i) target head tail with
  | none => .done (fun _ => [])
  | some (pre, u, l, post) =>
    let resumeAt := fun x v => next (splice t k i target (hidden ++ pre) u l post x v)
    if (ofLex (t.score i u)).1 = (ofLex target).1 then
      pad queries (resumeAt (t.endpoint u) (fun j => (ofLex (t.score j u)).1))
    else if (ofLex (t.score i l)).1 = (ofLex target).1 then
      pad queries (resumeAt (t.endpoint l) (fun j => (ofLex (t.score j l)).1))
    else
      readGap u l (t.endpoint u) (t.endpoint l)
        (ofLex target).1 resumeAt

/-- The only requirement on the physical operation concerns the particular
recorded interval requested and the real answer at that time. -/
def ReadsInterior (p : Profile n) (s : State (Fin n) K d) (k : K) (i : Fin n)
    (t : ℝ) (phys : K → Fin n → ℝ → ℝ) (readGap : Reader n budget queries) : Prop :=
  ∀ u ∈ s.chain k, ∀ l ∈ s.chain k,
    s.endpoint u ≤ s.endpoint l →
    phys k i (s.endpoint l) < t → t < phys k i (s.endpoint u) →
    ∀ resumeAt : ℝ → (Fin n → ℝ) → Program n budget,
      (∀ x v, x ∈ Set.Icc (s.endpoint u) (s.endpoint l) →
        (∀ j, v j = phys k j x) → v i = t → Verified p (resumeAt x v)) →
      Verified p (readGap u l (s.endpoint u) (s.endpoint l)
        t resumeAt)

/-- A well-formed returned state, including exact symbolic target, fresh
record and a physical realization of its score for every observer. -/
def Marked (s : State (Fin n) K d) (k : K) (i : Fin n) (b : Value d)
    (phys : K → Fin n → ℝ → ℝ) (r : State (Fin n) K (d+1)) : Prop :=
  Valid r phys ∧ r.next = s.next+1 ∧ r.score i s.next = liftValue b 0 ∧
    s.next ∈ r.chain k ∧
    (∀ j a, a ∈ s.chain j → a ∈ r.chain j) ∧
    (∀ a, a < s.next → r.endpoint a = s.endpoint a) ∧
    (∀ j a, a < s.next → r.score j a = (trimLift s k i b).score j a)

theorem markTree_ok (p : Profile n) (s : State (Fin n) K d) (k : K)
    (i : Fin n) (b : Value d) (hidden : List ℕ) (head : ℕ) (mid : List ℕ) (last : ℕ)
    (parts : s.chain k = hidden ++ head :: (mid ++ [last]))
    (affords : b ≤ s.score i head) (positive : s.score i last < b)
    (phys : K → Fin n → ℝ → ℝ) (valid : Valid s phys) (mono : ∀ j, Antitone (phys k j))
    (readGap : Reader n budget queries) (legal : ReadsInterior p s k i (ofLex b).1 phys readGap)
    (next : State (Fin n) K (d+1) → Program n budget)
    (postcond : ∀ r, Marked s k i b phys r →
      (∃ cut : ℝ → ℝ → ℝ, mark s k i b hidden head (mid ++ [last]) cut (phys k) = some r) →
      Verified p (next r)) :
    Verified p (markTree s k i b hidden head (mid ++ [last]) readGap next) := by
  let t := trimLift s k i b
  let target := liftValue b 0
  have tv : Valid t phys := valid.refine _
  obtain ⟨pre,u,l,post,scan,shape,high,low⟩ :=
    scan_lift s k i b hidden head mid last parts affords positive
  have chain : t.chain k = (hidden ++ pre) ++ u :: l :: post := by
    change s.chain k = _
    rw [parts,shape,List.append_assoc]
  have hu : u ∈ t.chain k := by rw [chain]; simp
  have hl : l ∈ t.chain k := by rw [chain]; simp
  have horder := tv.sorted k
  rw [chain] at horder
  have near : t.Before u l := (List.pairwise_cons.mp
    (List.pairwise_append.mp horder).2.1).1 l List.mem_cons_self
  have realU := tv.realizes k u hu
  have realL := tv.realizes k l hl
  have ok (x : ℝ) (v : Fin n → ℝ) (hx : x ∈ Set.Icc (t.endpoint u) (t.endpoint l))
      (he : ∀ j, v j = phys k j x) (hit : v i = (ofLex target).1)
      (hxpick : pick (t.endpoint u) (t.endpoint l) (ofLex (t.score i u)).1
        (ofLex (t.score i l)).1 (ofLex target).1 (fun _ _ => x) = x) :
      Verified p (next (splice t k i target (hidden ++ pre) u l post x v)) := by
    let q := Trimming.insertScores i (fun j => t.score j l) (fun j => t.score j u) v target
    have facts := Trimming.insertScores_certified i (fun j => t.score j l) (fun j => t.score j u)
      v target near.2 (fun j => (realL j).trans_le ((mono j hx.2).trans_eq (he j).symm))
      (fun j => (he j).trans_le ((mono j hx.1).trans_eq (realU j).symm)) hit low high
    apply postcond
    · refine ⟨valid_insert tv chain hx.1 hx.2 (fun j => (facts.2.2 j).2)
        (fun j => (facts.2.2 j).1) (fun j => (facts.2.1 j).trans (he j)), rfl, ?_, ?_, ?_, ?_, ?_⟩
      · change (Records.insert t k (hidden ++ pre) u l post x q).score i t.next = target
        simpa using facts.1
      · change t.next ∈ (Records.insert t k (hidden ++ pre) u l post x q).chain k
        simp [Records.insert]
      · intro j a ha
        change a ∈ (Records.insert t k (hidden ++ pre) u l post x q).chain j
        by_cases hj : j = k
        · subst j
          exact (mem_inserted chain).2 (Or.inr ha)
        · rw [insert_chain_else hj]
          exact ha
      · intro a ha
        exact insert_endpoint_old (s:=t) ha
      · intro j a ha
        exact insert_score_old (s:=t) j ha
    · use fun _ _ => x
      unfold mark
      simp only [scan, Option.map_some]
      change some (splice t k i target (hidden ++ pre) u l post
        (pick (t.endpoint u) (t.endpoint l) (ofLex (t.score i u)).1
          (ofLex (t.score i l)).1 (ofLex target).1 (fun _ _ => x))
        (fun j => phys k j (pick (t.endpoint u) (t.endpoint l) (ofLex (t.score i u)).1
          (ofLex (t.score i l)).1 (ofLex target).1 (fun _ _ => x)))) = _
      rw [hxpick, show (fun j => phys k j x) = v from (funext he).symm]
  unfold markTree
  simp only [scan]
  by_cases upper : (ofLex (t.score i u)).1 = (ofLex target).1
  · rw [if_pos upper]
    exact pad_ok p _ _ (ok _ _ ⟨le_rfl,near.1⟩ realU upper (by simp [pick,upper,t]))
  · rw [if_neg upper]
    by_cases lower : (ofLex (t.score i l)).1 = (ofLex target).1
    · rw [if_pos lower]
      exact pad_ok p _ _ (ok _ _ ⟨near.1,le_rfl⟩ realL lower (by simp [pick,upper,lower,t]))
    · rw [if_neg lower]
      have lo : phys k i (t.endpoint l) < (ofLex b).1 := by
        rw [← realL i]
        exact lt_of_le_of_ne (Prod.Lex.monotone_fst _ _ low.le) lower
      have hi : (ofLex b).1 < phys k i (t.endpoint u) := by
        rw [← realU i]
        exact lt_of_le_of_ne (Prod.Lex.monotone_fst (liftValue b 0)
          ((trimLift s k i b).score i u) high.le) (Ne.symm upper)
      apply legal u hu l hl near.1 lo hi
      intro x v hx he hit
      exact ok x v hx he hit (by simp [pick,upper,lower])


end AzizMackenzie.RecordTree
