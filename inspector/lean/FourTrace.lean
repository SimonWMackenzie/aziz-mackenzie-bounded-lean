import FourRoundQueries
import FourRunner

/-! Recover the actual runner-up split from one invocation of the four-agent
query dispatcher. The proof covers all three candidate markers at once. -/
namespace AzizMackenzie.FourTrace
open Target MeasureTheory Finset FourRoundQueries
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table
abbrev Shape := FourShape.Shape
abbrev Score := FourRoundQueries.Score

def observed (rs : List (Physical.Result 4)) (i : I) (j : Fin 2) : Physical.Result 4 :=
  rs[j.val*3+i.val]?.getD ⟨[],[],[]⟩

theorem observation (P : Profile 4) (qs : I → Fin 2 → FourMarks.Request)
    (rs : List (Physical.Result 4))
    (ans : List.Forall₂ (FourMarks.Answered P) (six qs) rs) (i : I) (j : Fin 2) :
    FourMarks.Answered P (qs i j) (observed rs i j) := by
  have b : j.val*3+i.val < (six qs).length := by
    change j.val*3+i.val < 6
    omega
  have br : j.val*3+i.val < rs.length := ans.length_eq ▸ b
  have eq : (six qs)[j.val*3+i.val] = qs i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have h := ans.get b br
  simpa only [List.get_eq_getElem,eq,observed,getElem?_pos,br,Option.getD_some] using h

noncomputable def pool (rank : I → A → Score) (s : Shape) (a : A) : Finset I :=
  univ.filter fun i => rank i (fallback s rank i) < rank i a

private theorem from_support (rank : I → A → Score) (T : Finset A) (s : Shape) (a : A)
    (out : ∀ i, fallback s rank i ∉ T) (support : FourShape.Supported rank T a) :
    2 ≤ (pool rank s a).card := by
  obtain ⟨u,w,uw,h1,h2⟩ := support
  exact one_lt_card.mpr ⟨u,by simp [pool,h1 _ (out u)],w,by simp [pool,h2 _ (out w)],uw⟩

theorem two_markers (rank : I → A → Score) (s : Shape) (valid : FourShape.Valid rank s)
    (j : Fin 2) (a : A) (h : slot s j = some a) : 2 ≤ (pool rank s a).card := by
  cases s with
  | direct => contradiction
  | single k =>
    have mem (i : I) : fallback (.single k) rank i ∈ wholes (.single k) :=
      FourShape.best_mem _ _ _
    have out (i : I) : fallback (.single k) rank i ∉ ({k}:Finset A) := by
      simpa [wholes] using mem i
    have eq : k = a := by fin_cases j <;> simp_all [slot]
    subst a
    exact from_support _ _ _ k out valid.1
  | double k l =>
    have mem (i : I) : fallback (.double k l) rank i ∈ wholes (.double k l) :=
      FourShape.best_mem _ _ _
    have out (i : I) : fallback (.double k l) rank i ∉ ({k,l}:Finset A) := by
      have ne := mem i
      simp only [wholes,mem_erase,mem_univ,and_true] at ne
      simp [ne.1,ne.2]
    have eq : k = a ∨ l = a := by fin_cases j <;> simp_all [slot]
    rcases eq with rfl|rfl
    · exact from_support _ _ _ k out valid.2.1
    · exact from_support _ _ _ l out valid.2.2

def threshold (role : Equiv.Perm A) (i : I) (ls : List Table) (f : A) : ℝ :=
  Physical.amount (role i.castSucc) (block ls f)

noncomputable def held (rank : I → A → Score) (rs : List (Physical.Result 4))
    (order : Equiv.Perm I) (s : Shape) (a : A) (j : Fin 2) : Physical.Result 4 :=
  let row := fun i => observed rs i j
  row (FourRunner.runner (pool rank s a) row order)

/-- The physical split selected by the correction is an actual reply on
this very grid label, carrying its certified partition of the old cells. -/
theorem held_reply (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Equiv.Perm I) (ls : List Table) (s : Shape) (j : Fin 2) (a : A)
    (picked : slot s j = some a) (valid : FourShape.Valid (score role tie ls) s)
    (rs : List (Physical.Result 4))
    (answers : List.Forall₂ (FourMarks.Answered P) (six (request role tie ls s)) rs) :
    ∃ (i : A) (t : ℝ), Physical.Certified (PhysicalTarget.profileVal P) i
      (block ls a) t (held (score role tie ls) rs order s a j) := by
  let rank := score role tie ls
  let act := pool rank s a
  let m := fun i => observed rs i j
  let r := FourRunner.runner act m order
  obtain ⟨_,hr,_,_,_⟩ := FourRunner.select act (two_markers _ _ valid j a picked) m order
  have cmp : score role tie ls r (fallback s (score role tie ls) r) <
        score role tie ls r a := (mem_filter.mp hr).2
  have h := observation P _ rs answers r j
  simp only [request,picked,if_pos cmp] at h
  exact ⟨_,_,h.1⟩

/-- The query-realized suffix's values and runner-up metadata certify one
of the effective contests used by the award routine. -/
theorem award_data (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Equiv.Perm I) (ls : List Table) (s : Shape) (j : Fin 2) (a : A)
    (picked : slot s j = some a) (valid : FourShape.Valid (score role tie ls) s)
    (rs : List (Physical.Result 4))
    (answers : List.Forall₂ (FourMarks.Answered P) (six (request role tie ls s)) rs)
    (good : Physical.TableValid (PhysicalTarget.profileVal P) (block ls a))
    (sorted : IntervalLists.Ordered ((block ls a).map Physical.Cell.ends)) :
    let rank := score role tie ls
    let t := fun i => threshold role i ls (fallback s rank i)
    let m := fun i => observed rs i j
    let act := pool rank s a
    let cut := held rank rs order s a j
    let w := FourRunner.winner act m order
    let r := FourRunner.runner act m order
    w ≠ r ∧ t w ≤ Physical.amount (role w.castSucc) cut.right ∧
      Physical.amount (role r.castSucc) cut.right = t r ∧
      ∀ i, i ≠ w → Physical.amount (role i.castSucc) cut.right ≤ t i := by
  let rank := score role tie ls
  let t := fun i => threshold role i ls (fallback s rank i)
  let m := fun i => observed rs i j
  let act := pool rank s a
  have answer (i : I) (h : i ∈ act) :
      FourMarks.Answered P ⟨role i.castSucc,block ls a,t i⟩ (m i) := by
    have cmp : score role tie ls i (fallback s (score role tie ls) i) <
        score role tie ls i a := (mem_filter.mp h).2
    simpa only [request,picked,if_pos cmp] using observation P _ rs answers i j
  apply FourRunner.suffix_contest P role (block ls a) t act (two_markers _ _ valid j a picked)
    m order (fun i hi => (answer i hi).2.1) (fun i hi => (answer i hi).2.2)
  · intro i skip
    letI := P.finite (role i.castSucc)
    have raw : Physical.amount (role i.castSucc) (block ls a) ≤ t i := by
      have cmp : rank i a ≤ rank i (fallback s rank i) := by
        exact le_of_not_gt (fun e => skip (mem_filter.mpr ⟨mem_univ _,e⟩))
      rcases Prod.Lex.toLex_le_toLex.mp cmp with h|⟨h,_⟩
      · exact h.le
      · exact h.le
    refine le_trans ?_ raw
    rw [PhysicalTarget.cached_union_value P _ _ good sorted]
    exact measureReal_mono Set.inter_subset_left
  · intro i hi
    have ok := (answer i hi).1.rightValid
    cases e : (m i).right with
    | nil => simp [FourMarks.pos,e]
    | cons c cs =>
      have cv := ok c (by simp [e])
      simpa [FourMarks.pos,e] using cv.left.1
end AzizMackenzie.FourTrace

