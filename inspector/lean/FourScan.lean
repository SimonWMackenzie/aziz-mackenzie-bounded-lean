import FourCorrection

/-! An executable finite list of all 24 physical reassigments and all four
rows. Selecting the first globally envy-free candidate uses the existing
values and preserves a proposed historical choice whenever that choice works. -/
namespace AzizMackenzie.FourScan
open Finset
abbrev A := Fin 4
abbrev Tuple := A × A × A × A
abbrev Candidate := A × Tuple

def asFun (q : Tuple) : A → A := ![q.1,q.2.1,q.2.2.1,q.2.2.2]
def asTuple (p : A → A) : Tuple := (p 0,p 1,p 2,p 3)
theorem asFun_tuple (p : A → A) : asFun (asTuple p) = p := by
  funext i
  fin_cases i <;> rfl

def distinct (q : Tuple) : Bool :=
  let (a,b,c,d) := q
  decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)

def tuples : List Tuple := do
  let a ← List.finRange 4
  let b ← List.finRange 4
  let c ← List.finRange 4
  let d ← List.finRange 4
  return (a,b,c,d)

def perms : List Tuple := tuples.filter distinct

theorem exactly_24 : perms.length = 24 := by decide +kernel
theorem listed (q : Tuple) (valid : distinct q = true) : q ∈ perms := by
  have all : ∀ t : Tuple, t ∈ tuples := by decide +kernel
  exact List.mem_filter.mpr ⟨all _,valid⟩

theorem assigned (q : Tuple) (valid : distinct q = true) : ∀ j, ∃! i, asFun q i = j := by
  have all : ∀ t : Tuple, distinct t = true → ∀ j, ∃! i, asFun t i = j := by
    unfold ExistsUnique
    decide +kernel
  exact all _ valid

theorem tuple_distinct (p : A → A) (bij : ∀ j, ∃! i, p i = j) : distinct (asTuple p) = true := by
  have inj : Function.Injective p := by
    intro a b eq
    obtain ⟨_,_,one⟩ := bij (p b)
    exact (one a eq).trans (one b rfl).symm
  simp only [asTuple,distinct,decide_eq_true_eq]
  exact ⟨fun e => (by decide : (0:A) ≠ 1) (inj e),
    fun e => (by decide : (0:A) ≠ 2) (inj e),
    fun e => (by decide : (0:A) ≠ 3) (inj e),
    fun e => (by decide : (1:A) ≠ 2) (inj e),
    fun e => (by decide : (1:A) ≠ 3) (inj e),
    fun e => (by decide : (2:A) ≠ 3) (inj e)⟩

def allCandidates : List Candidate := (List.finRange 4).flatMap fun r => perms.map (r,·)
theorem exactly_96 : allCandidates.length = 96 := by decide +kernel

def accepts (v : A → A → A → ℝ) (whole : A → A → Prop) (c : Candidate) : Prop :=
  let (r,t) := c
  let p := asFun t
  distinct t = true ∧ p 0 ≠ 0 ∧ whole r (p 3) ∧
    ∀ i j, (∑ s ∈ univ.erase r, v s i j) + v r i (p j) ≤
      (∑ s ∈ univ.erase r, v s i i) + v r i (p i)

noncomputable def find (v : A → A → A → ℝ) (whole : A → A → Prop)
    (suggested : Option Candidate) : Option Candidate := by
  classical
  exact (suggested.toList ++ allCandidates).find? (fun c => decide (accepts v whole c))

theorem find_ok (v : A → A → A → ℝ) (whole : A → A → Prop) (suggested : Option Candidate)
    (can : ∃ (r : A) (p : A → A), (∀ j, ∃! i, p i = j) ∧ p 0 ≠ 0 ∧ whole r (p 3) ∧
      ∀ i j, (∑ s ∈ univ.erase r, v s i j) + v r i (p j) ≤
        (∑ s ∈ univ.erase r, v s i i) + v r i (p i)) :
    ∃ c, find v whole suggested = some c ∧ accepts v whole c := by
  classical
  obtain ⟨r,p,bij,moved,kept,ef⟩ := can
  have valid := tuple_distinct p bij
  let c : Candidate := (r,asTuple p)
  have accept : accepts v whole c := by
    simpa only [accepts,c,asFun_tuple] using And.intro valid ⟨moved,kept,ef⟩
  have member : c ∈ suggested.toList ++ allCandidates := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨r,?_,List.mem_map.mpr ⟨_,listed _ valid,rfl⟩⟩
    fin_cases r <;> decide
  unfold find
  generalize h : (suggested.toList ++ allCandidates).find?
    (fun z => decide (accepts v whole z)) = out
  cases out with
  | none =>
    have fail := List.find?_eq_none.mp h c member
    simp [accept] at fail
  | some z => exact ⟨z,rfl,by simpa using List.find?_some h⟩

theorem keep_preferred (v : A → A → A → ℝ) (whole : A → A → Prop)
    (c : Candidate) (valid : accepts v whole c) :
    find v whole (some c) = some c := by simp [find,valid]
end AzizMackenzie.FourScan

