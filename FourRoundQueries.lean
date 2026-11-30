import FourMarks
import FourShape
import ResidueGrid
import Mathlib.Data.Prod.Lex

/-! Four-agent Core, from a cached physical residue through all historical
marking queries. The actual cutter and noncutters may be permuted on every
call. The tie rank is an explicit per-agent permutation on the four labels. -/
namespace AzizMackenzie.FourRoundQueries
open Target Finset
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table
abbrev Shape := FourShape.Shape
abbrev Score := ℝ ×ₗ A

def block (ls : List Table) (a : A) : Table := ls[a.val]?.getD []

noncomputable def score (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (ls : List Table) (i : I) (a : A) : Score :=
  toLex (Physical.amount (role i.castSucc) (block ls a), tie i a)

theorem score_injective (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (ls : List Table) (i : I) : Function.Injective (score role tie ls i) := by
  intro a b eq
  exact (tie i).injective (congrArg (fun x : Score => (ofLex x).2) eq)

def slot : Shape → Fin 2 → Option A
  | .direct, _ => none
  | .single a, j => if j=0 then some a else none
  | .double a b, j => if j=0 then some a else some b

def wholes : Shape → Finset A
  | .direct => univ
  | .single a => univ.erase a
  | .double a b => (univ.erase a).erase b

theorem has_whole (s : Shape) : (wholes s).Nonempty := by
  cases s with
  | direct => exact univ_nonempty
  | single a => fin_cases a <;> decide
  | double a b => fin_cases a <;> fin_cases b <;> decide

noncomputable def fallback (s : Shape) (rank : I → A → Score) (i : I) : A :=
  FourShape.best (rank i) (wholes s) (has_whole s)

noncomputable def request (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (ls : List Table) (s : Shape) (i : I) (j : Fin 2) : FourMarks.Request :=
  match slot s j with
  | none => ⟨role i.castSucc, [], 0⟩
  | some a =>
      let f := fallback s (score role tie ls) i
      let b := if score role tie ls i f < score role tie ls i a then f else a
      ⟨role i.castSucc, block ls a, Physical.amount (role i.castSucc) (block ls b)⟩

def six {X : Type*} (get : I → Fin 2 → X) : List X :=
  [get 0 0,get 1 0,get 2 0,get 0 1,get 1 1,get 2 1]

private theorem amount_nonneg (P : Profile 4) (val : Table) (i : A)
    (legal : Physical.TableValid (PhysicalTarget.profileVal P) val) :
    0 ≤ Physical.amount i val := by
  induction val with
  | nil => exact le_rfl
  | cons c cs ih =>
    have hc := legal c (by simp)
    have ht := ih (fun d hd => legal d (List.mem_cons_of_mem _ hd))
    change 0 ≤ c.cached i + Physical.amount i cs
    rw [hc.values i]
    exact add_nonneg ((PhysicalTarget.profileVal P i).nonneg hc.left hc.right hc.order) ht

theorem requests_legal (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (ls : List Table) (s : Shape)
    (good : ∀ a, Physical.TableValid (PhysicalTarget.profileVal P) (block ls a) ∧
        IntervalLists.Ordered ((block ls a).map Physical.Cell.ends)) :
    ∀ q ∈ six (request role tie ls s), FourMarks.Legal P q := by
  have valid (i : I) (j : Fin 2) : FourMarks.Legal P (request role tie ls s i j) := by
    unfold request
    cases e : slot s j with
    | none => simp [FourMarks.Legal,Physical.TableValid,IntervalLists.Ordered,Physical.amount]
    | some a =>
      dsimp only
      let f := fallback s (score role tie ls) i
      by_cases cmp : score role tie ls i f < score role tie ls i a
      · have amount : Physical.amount (role i.castSucc) (block ls f) ≤
            Physical.amount (role i.castSucc) (block ls a) := by
          rcases Prod.Lex.toLex_lt_toLex.mp cmp with h|⟨h,_⟩
          · exact h.le
          · exact h.le
        dsimp only [f] at cmp
        unfold FourMarks.Legal
        simp only [if_pos cmp]
        exact ⟨(good a).1,(good a).2,amount_nonneg P (block ls f) _ (good f).1,amount⟩
      · dsimp only [f] at cmp
        unfold FourMarks.Legal
        simp only [if_neg cmp]
        exact ⟨(good a).1,(good a).2,amount_nonneg P (block ls a) _ (good a).1,le_rfl⟩
  intro q h
  simp only [six, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact valid _ _

/-- The continuation gets the actual four successive grid labels, choice
of effective contests and every physical mark in label-major order. Inactive
requests reuse the entire cached block and ask no physical query. -/
noncomputable def run {k : ℕ} (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (xs : Table) (next : List Table → Shape → List (Physical.Result 4) → Program 4 k) :
    Program 4 (ResidueGrid.height 4 (k+30) 3) :=
  ResidueGrid.equalParts (role 3) 3 xs fun ls =>
    let s := FourShape.coreShape (score role tie ls)
    FourMarks.collect (six (request role tie ls s)) (next ls s)

theorem run_ok {k : ℕ} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (xs : Table) (good : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends))
    (next : List Table → Shape → List (Physical.Result 4) → Program 4 k)
    (post : ∀ ls s rs, ls.length = 4 →
      ResidueGrid.Chain (PhysicalTarget.profileVal P) (role 3)
        (Physical.amount (role 3) xs / 4) xs ls →
      FourShape.Valid (score role tie ls) s →
      List.Forall₂ (FourMarks.Answered P) (six (request role tie ls s)) rs →
      Verified P (next ls s rs)) : Verified P (run role tie xs next) := by
  apply ResidueGrid.equalParts_ok P (role 3) 3 xs good
  intro ls count chain
  apply FourMarks.collect_ok P
  · apply requests_legal
    intro a
    have bound : a.val < ls.length := by rw [count]; exact a.isLt
    simpa [block,bound] using chain.valid_ordered ord ls[a.val] (List.getElem_mem bound)
  · intro rs answers
    apply post _ _ _ count
    · convert chain using 1 <;> norm_num
    · exact FourShape.coreShape_ok _ (score_injective _ _ _)
    · exact answers

theorem height (k : ℕ) : ResidueGrid.height 4 (k+30) 3 = k+45 := rfl
end AzizMackenzie.FourRoundQueries

