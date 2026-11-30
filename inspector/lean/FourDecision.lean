import FourScan
import FourAward
import FourShape

/-! Choose an allocation of the four physical Core labels using the
cached values. Keep the historical award whenever it meets the checked
conditions. The fallback searches the same 24 bijections of actual labels. -/
namespace AzizMackenzie.FourDecision
open FourScan
abbrev A := Fin 4
abbrev I := Fin 3

inductive Kind | direct | one | two
  deriving DecidableEq

def full (k : Kind) (a : A) : Prop :=
  match k with
  | .direct => True | .one => a ≠ 0 | .two => a = 2 ∨ a = 3

def Good (v : A → A → ℝ) (k : Kind) (watch : List I) (p : A → A) : Prop :=
  (∀ j, ∃! i, p i = j) ∧ full k (p 3) ∧
   (∀ i ∈ watch, ¬ full k (p i.castSucc)) ∧ ∀ i j, v i j ≤ v i (p i)

theorem direct_exists (v : A → A → ℝ) (f : I → A) (inj : Function.Injective f)
    (fav : ∀ (i : I) j, v i.castSucc j ≤ v i.castSucc (f i))
    (uniform : ∀ j k, v 3 j ≤ v 3 k) : ∃ p, Good v .direct [] p := by
  obtain ⟨p,bij,ef⟩ := FourAward.direct_allocated v f inj fav uniform
  exact ⟨p,bij,trivial,by simp,ef⟩

theorem single_exists (v : A → A → ℝ) (f : I → A) (out : ∀ i, f i ≠ 0)
    (best : ∀ (i : I) j, j ≠ 0 → v i.castSucc j ≤ v i.castSucc (f i))
    (c : FourAward.Contest (fun i => v i.castSucc) (fun i => v i.castSucc (f i)) 0)
    (different : ∀ i j, i ≠ c.winner → j ≠ c.winner → i ≠ j → f i ≠ f j)
    (uniform : ∀ j k, k ≠ 0 → v 3 j ≤ v 3 k) : ∃ p, Good v .one [] p := by
  obtain ⟨p,bij,whole,ef⟩ := FourAward.one_allocated v f out best c different uniform
  exact ⟨p,bij,whole,by simp,ef⟩

theorem double_exists (v : A → A → ℝ) (t : I → ℝ)
    (c : FourAward.Contest (fun i => v i.castSucc) t 0)
    (d : FourAward.Contest (fun i => v i.castSucc) t 1)
    (best : ∀ i : I, t i = max (v i.castSucc 2) (v i.castSucc 3))
    (uniform : ∀ j, v 3 j ≤ v 3 2) (same : v 3 2 = v 3 3) :
    ∃ p, Good v .two [c.winner,d.winner] p := by
  obtain ⟨p,bij,whole,a,b,ef⟩ := FourAward.two_allocated v t c d best uniform same
  refine ⟨p,bij,whole,?_,ef⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · rcases a with h|h <;> simp [full,h]
  · rcases b with h|h <;> simp [full,h]

noncomputable def select (v : A → A → ℝ) (k : Kind) (watch : List I) (suggested : A → A) :
    A → A := by
  classical
  let result := (asTuple suggested :: perms).find? (fun t => decide (Good v k watch (asFun t)))
  exact asFun (result.getD (asTuple suggested))

theorem select_ok (v : A → A → ℝ) (k : Kind) (watch : List I) (suggested : A → A)
    (possible : ∃ p, Good v k watch p) : Good v k watch (select v k watch suggested) := by
  classical
  obtain ⟨p,good⟩ := possible
  have inList : asTuple p ∈ asTuple suggested :: perms :=
    List.mem_cons_of_mem _ (listed _ (tuple_distinct p good.1))
  have isGood : Good v k watch (asFun (asTuple p)) := by simpa only [asFun_tuple] using good
  unfold select
  cases h : (asTuple suggested :: perms).find? (fun t => decide (Good v k watch (asFun t))) with
  | none =>
    have nope := List.find?_eq_none.mp h _ inList
    simp [isGood] at nope
  | some q => simpa using List.find?_some h

theorem preferred (v : A → A → ℝ) (k : Kind) (watch : List I) (suggested : A → A)
    (good : Good v k watch suggested) : select v k watch suggested = suggested := by
  classical
  simp [select,asFun_tuple,good]
end AzizMackenzie.FourDecision

