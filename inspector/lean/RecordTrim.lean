import LiftScan
import InsertRecord
import InterpolateRule

/-! One SubCore mark on a finite available suffix. The input describes the
hidden prefix and the first available record. Only comparisons of recorded
values are used in the scan. At a cached endpoint the cut callback is not
consulted. In the remaining case its two arguments are the left endpoint
and the mass to be removed by a Robertson--Webb Cut. The value reader
returns each observer's suffix mass at the resulting common endpoint. -/
namespace AzizMackenzie.Records

variable {A K : Type} [DecidableEq A] [DecidableEq K] {d : ℕ}

noncomputable def pick (a z hi lo target : ℝ) (cut : ℝ → ℝ → ℝ) : ℝ :=
  if hi = target then a
  else if lo = target then z else cut a (hi - target)

private theorem pick_ok (v : ℝ → ℝ) (a z hi lo t : ℝ) (cut : ℝ → ℝ → ℝ)
    (order : a ≤ z) (ha : hi = v a) (hz : lo = v z)
    (below : lo ≤ t) (above : t ≤ hi)
    (legal : lo < t → t < hi → cut a (hi-t) ∈ Set.Icc a z ∧ v (cut a (hi-t)) = t) :
    pick a z hi lo t cut ∈ Set.Icc a z ∧ v (pick a z hi lo t cut) = t := by
  by_cases h : hi = t
  · simpa [pick,h] using And.intro (Set.left_mem_Icc.mpr order) (ha.symm.trans h)
  · by_cases l : lo = t
    · simpa [pick,h,l] using And.intro (Set.right_mem_Icc.mpr order) (hz.symm.trans l)
    · simpa [pick,h,l] using legal (lt_of_le_of_ne below l) (lt_of_le_of_ne above (Ne.symm h))

/-- Complete one insertion using the caller's split into hidden prefix
and available suffix (head followed by tail). -/
noncomputable def mark (s : State A K d) (k : K) (i : A) (b : Value d)
    (hidden : List ℕ) (head : ℕ) (tail : List ℕ)
    (cut : ℝ → ℝ → ℝ) (readSuffix : A → ℝ → ℝ) :
    Option (State A K (d+1)) :=
  let t := trimLift s k i b
  let target := liftValue b 0
  (GapScan.locate (t.score i) target head tail).map fun (pre,u,l,post) =>
    let x := pick (t.endpoint u) (t.endpoint l)
      (ofLex (t.score i u)).1 (ofLex (t.score i l)).1 (ofLex target).1 cut
    let scores := Trimming.insertScores i (fun j => t.score j l) (fun j => t.score j u)
      (fun j => readSuffix j x) target
    insert t k (hidden ++ pre) u l post x scores

private theorem neighbors {T : Type} {rel : T → T → Prop} (pre post : List T) (u l : T)
    (ordered : (pre ++ u :: l :: post).Pairwise rel) : rel u l :=
  (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 l List.mem_cons_self

/-- The complete deterministic record update succeeds on an available
suffix whenever the trimmer's target is affordable and strictly above
the final record. This quantifies over the actual admissible oracle reply.
The new ID is fresh globally, its score is the stored scalar with a zero
appended, and every label still has one ordered list for all observers. -/
theorem mark_certified {s : State A K d} (k : K) (i : A) (b : Value d)
    (hidden : List ℕ) (head : ℕ) (mid : List ℕ) (last : ℕ)
    (parts : s.chain k = hidden ++ head :: (mid ++ [last]))
    (affords : b ≤ s.score i head) (positive : s.score i last < b)
    (phys : K → A → ℝ → ℝ) (valid : Valid s phys)
    (mono : ∀ j, Antitone (phys k j))
    (cut : ℝ → ℝ → ℝ)
    (legal : ∀ a z t, a ≤ z → phys k i z < t → t < phys k i a →
      cut a (phys k i a - t) ∈ Set.Icc a z ∧ phys k i (cut a (phys k i a - t)) = t) :
    ∃ result, mark s k i b hidden head (mid ++ [last]) cut (phys k) = some result ∧
      Valid result phys ∧ result.next = s.next+1 ∧
      result.score i s.next = liftValue b 0 ∧ s.next ∈ result.chain k := by
  let t := trimLift s k i b
  let target := liftValue b 0
  have hv : Valid t phys := valid.refine _
  obtain ⟨pre,u,l,post,scan,shape,up,low⟩ := scan_lift s k i b hidden head mid last parts affords positive
  have chain : t.chain k = (hidden ++ pre) ++ u :: l :: post := by
    change s.chain k = _
    rw [parts, shape, List.append_assoc]
  have ut : u ∈ t.chain k := by rw [chain]; simp
  have lt' : l ∈ t.chain k := by rw [chain]; simp
  have sorted := hv.sorted k
  rw [chain] at sorted
  have near : t.Before u l := neighbors (hidden ++ pre) post u l sorted
  let x := pick (t.endpoint u) (t.endpoint l)
    (ofLex (t.score i u)).1 (ofLex (t.score i l)).1 (ofLex target).1 cut
  have hu := hv.realizes k u ut i
  have hl := hv.realizes k l lt' i
  have choice : x ∈ Set.Icc (t.endpoint u) (t.endpoint l) ∧ phys k i x = (ofLex target).1 := by
    apply pick_ok (phys k i) _ _ _ _ _ cut near.1 hu hl
    · exact Prod.Lex.monotone_fst _ _ low.le
    · exact Prod.Lex.monotone_fst _ _ up.le
    · rw [hu,hl]
      exact legal _ _ _ near.1
  let q := Trimming.insertScores i (fun j => t.score j l) (fun j => t.score j u)
    (fun j => phys k j x) target
  have vals := Trimming.insertScores_certified i (fun j => t.score j l) (fun j => t.score j u)
    (fun j => phys k j x) target near.2
    (fun j => (hv.realizes k l lt' j).trans_le (mono j choice.1.2))
    (fun j => (mono j choice.1.1).trans_eq (hv.realizes k u ut j).symm) choice.2 low up
  use insert t k (hidden ++ pre) u l post x q
  refine ⟨?_, valid_insert hv chain choice.1.1 choice.1.2 (fun j => (vals.2.2 j).2)
    (fun j => (vals.2.2 j).1) vals.2.1, rfl, ?_, ?_⟩
  · change (GapScan.locate (t.score i) target head (mid ++ [last])).map _ = _
    rw [scan]
    rfl
  · change (insert t k (hidden ++ pre) u l post x q).score i t.next = target
    simpa using vals.1
  · change t.next ∈ (insert t k (hidden ++ pre) u l post x q).chain k
    simp [insert]

/-- A hidden record cannot receive the equality bump when the target is
affordable on the selected available suffix. Thus lifting all equal records
on the selected label has exactly the effect of searching the available list. -/
theorem hidden_above {s : State A K d} {k : K} {i : A} {b : Value d}
    {hidden tail : List ℕ} {head r : ℕ} {phys : K → A → ℝ → ℝ}
    (valid : Valid s phys) (parts : s.chain k = hidden ++ head :: tail)
    (hr : r ∈ hidden) (affordable : b ≤ s.score i head) :
    b < s.score i r := by
  have sorted := valid.sorted k
  rw [parts] at sorted
  have h := (List.pairwise_append.mp sorted).2.2 _ hr _ List.mem_cons_self
  exact affordable.trans_lt (h.2 i)

/-- Physical endpoints of all older records survive an actual trim.
Any other old observer-label pair retains its numerical value exactly,
with the new zero coordinate appended. -/
theorem mark_preserves {s : State A K d} {k : K} {i : A} {b : Value d}
    {hidden : List ℕ} {head : ℕ} {tail : List ℕ}
    {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ} {z : State A K (d+1)}
    (run : mark s k i b hidden head tail cut readSuffix = some z)
    {r : ℕ} (old : r < s.next) (j : A) (off : j ≠ i ∨ r ∉ s.chain k) :
    z.endpoint r = s.endpoint r ∧ z.score j r = liftValue (s.score j r) 0 := by
  let t := trimLift s k i b
  change (GapScan.locate (t.score i) (liftValue b 0) head tail).map _ = some z at run
  cases h : GapScan.locate (t.score i) (liftValue b 0) head tail with
  | none => simp [h] at run
  | some data =>
    obtain ⟨pre,u,l,post⟩ := data
    simp only [h, Option.map_some, Option.some.injEq] at run
    subst z
    constructor
    · exact insert_endpoint_old (s := t) old
    · exact (insert_score_old (s := t) j old).trans (trimLift_untouched s k i b j r off)

end AzizMackenzie.Records

