import Selfridge
import SelfridgeLeaf
import SelfridgeGeometry

/-! The eight-query sharing of the trimmings. A physical division and the
value comparisons for the three main holdings are passed by the first phase.
The proof below obtains all further geometry and preferences from query replies. -/

namespace AzizMackenzie.Selfridge
open Target Set MeasureTheory

private def giveScraps (p : Pick) (q : Three Block) (keep : Bool) (i : Fin 3) : Block :=
  byRole p.holder (if keep then ⟨q.second,q.first,q.third⟩ else ⟨q.third,q.first,q.second⟩) i

private def scrapOrder (p : Pick) (keep : Bool) : OrderThree :=
  match p,keep with
  | .first,true => .bca
  | .first,false => .cba
  | _,true => .bac
  | _,false => .cab

private theorem awarded_eq (p : Pick) (q : Three Block) (keep : Bool) (i : Fin 3) :
    giveScraps p q keep i = ((scrapOrder p keep).apply q).atIdx i := by
  cases p <;> cases keep <;> fin_cases i <;> rfl

private theorem scores_sorted (q : Three Block) (μ : Measure ℝ) :
    let sorted := (descending (q.map (fun b => b.mass μ))).apply q
    sorted.third.mass μ ≤ sorted.second.mass μ ∧ sorted.second.mass μ ≤ sorted.first.mass μ := by
  have h := descending_sorted (q.map (fun b => b.mass μ))
  dsimp only at h
  rw [apply_map] at h
  exact h

private theorem ordered_legal (p : Three Block) (o : OrderThree) (h : Legal3 p) :
    Legal3 (o.apply p) := by
  cases o <;> simp_all [Legal3,OrderThree.apply]

private theorem ordered_equal (p : Three Block) (o : OrderThree) (μ : Measure ℝ) (a : ℝ)
    (h : p.first.mass μ = a ∧ p.second.mass μ = a ∧ p.third.mass μ = a) :
    (o.apply p).first.mass μ = a ∧ (o.apply p).second.mass μ = a ∧
    (o.apply p).third.mass μ = a := by
  cases o <;> simp_all [OrderThree.apply]

private theorem award_choices (v : Profile 3) (p : Pick) (q : Three Block)
    (equal : q.first.mass (v.μ p.divider) = q.second.mass (v.μ p.divider) ∧
      q.third.mass (v.μ p.divider) = q.second.mass (v.μ p.divider))
    (sorted : q.third.mass (v.μ p.holder) ≤ q.second.mass (v.μ p.holder) ∧
      q.second.mass (v.μ p.holder) ≤ q.first.mass (v.μ p.holder)) :
    let keep := decide (q.third.mass (v.μ 0) ≤ q.second.mass (v.μ 0))
    let f := giveScraps p q keep
    (∀ j, (f j).mass (v.μ p.holder) ≤ (f p.holder).mass (v.μ p.holder)) ∧
    ((f p.divider).mass (v.μ 0) ≤ (f 0).mass (v.μ 0)) ∧
    (∀ j, (f j).mass (v.μ p.divider) = (f p.divider).mass (v.μ p.divider)) := by
  have ht := sorted.1.trans sorted.2
  dsimp only
  by_cases h : q.third.mass (v.μ 0) ≤ q.second.mass (v.μ 0)
  all_goals simp only [h, decide_true, decide_false]
  all_goals cases p <;> simp only [Pick.holder,Pick.divider] at *
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> simp_all [giveScraps, byRole, Pick.holder]
    · simp_all [giveScraps, byRole, Pick.holder] <;> exact h.le
    · intro j
      fin_cases j <;> simp_all [giveScraps, byRole, Pick.holder]

theorem shareSurplus_ok (v : Profile 3) (pick : Pick) (main : Three Block) (surplus : Block)
    (C : Set ℝ) (hp : surplus.Legal)
    (hm : Main.Division C (fun i => (byRole pick.holder main i).pts))
    (sep : Disjoint C surplus.pts) (cover : C ∪ surplus.pts = cake)
    (main_best : ∀ i j, i ≠ 0 →
      (byRole pick.holder main j).mass (v.μ i) ≤ (byRole pick.holder main i).mass (v.μ i))
    (eq_div : (byRole pick.holder main pick.divider).mass (v.μ 0) =
      (byRole pick.holder main 0).mass (v.μ 0))
    (eq_trim : (byRole pick.holder main pick.holder).mass (v.μ 0) + surplus.mass (v.μ 0) =
      (byRole pick.holder main 0).mass (v.μ 0)) :
    Verified v (shareSurplus pick main surplus) := by
  unfold shareSurplus
  apply thirds_ok v pick.divider surplus _ hp
  intro x y ha hmxy hb h₁ h₂ h₃
  let q : Three Block := ⟨surplus.left x,(surplus.right x).left y,(surplus.right x).right y⟩
  have lq : Legal3 q := ⟨ha, hmxy, hb⟩
  apply readThree_ok v pick.holder q _ lq
  let ord := descending (q.map (fun b => b.mass (v.μ pick.holder)))
  let sorted := ord.apply q
  let keep := decide (sorted.third.mass (v.μ 0) ≤ sorted.second.mass (v.μ 0))
  let give := giveScraps pick sorted keep
  have sorted_legal := ordered_legal q ord lq
  change Verified v (.eval 0 sorted.second.a sorted.second.b _)
  refine ⟨sorted_legal.2.1,sorted_legal.2.2,?_⟩
  change IsAllocation v.μ _
  letI := v.atomless 0
  rw [← sorted.second.mass_eq_value (v.μ 0), ← sorted.third.mass_eq_value (v.μ 0)]
  suffices hf : IsAllocation v.μ (leafAllocation (byRole pick.holder main) give) by
    change IsAllocation v.μ (fun j => [(byRole pick.holder main j).cell, (give j).cell]) at hf
    by_cases h : sorted.third.mass (v.μ 0) ≤ sorted.second.mass (v.μ 0)
    all_goals simpa only [give, giveScraps, keep, h, decide_true, decide_false, Bool.false_eq_true,
      if_true, if_false] using hf
  have divQ := ThirdsDivision surplus x y ha hmxy hb
  have divSorted := order_division q ord divQ
  have dg := order_division sorted (scrapOrder pick keep) divSorted
  have ds : Main.Division surplus.pts (fun i => (give i).pts) := by
    simpa only [give,awarded_eq] using dg
  have same := ordered_equal q ord (v.μ pick.divider) _ ⟨h₁,h₂,h₃⟩
  have ch := award_choices v pick sorted
    ⟨same.1.trans same.2.1.symm, same.2.2.trans same.2.1.symm⟩ (scores_sorted q _)
  have roles : (pick.holder = 1 ∧ pick.divider = 2) ∨ (pick.holder = 2 ∧ pick.divider = 1) := by
    cases pick <;> decide
  exact leaf_ok v _ _ C surplus pick.holder pick.divider hm ds sep cover
    roles main_best eq_div eq_trim ch.1 ch.2.1 ch.2.2

end AzizMackenzie.Selfridge

