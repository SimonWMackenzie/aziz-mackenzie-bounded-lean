import FourRotation

/-! Reindex the four historical calls together, so their common significant
recipient may be any noncutter. -/
namespace AzizMackenzie.FourCommon
open FourSupport Finset
abbrev A := Fin 4

theorem reassign (v : A → A → A → ℝ) (whole : A → A → Prop)
    (g : A) (g3 : g ≠ 3) (absent : ∀ r, ¬whole r g)
    (ef : ∀ r i j, v r i j ≤ v r i i) (cutter : ∀ r, whole r 3)
    (more : ∀ r, ∃ i, i ≠ 3 ∧ whole r i)
    (incoming : ∀ r k, ¬whole r k → ∃ i, i ≠ 3 ∧ i ≠ k ∧ Accept (v r) i k)
    (equal : ∀ r k, whole r k → ∀ j, v r 3 j ≤ v r 3 k) :
    ∃ (r : A) (p : Equiv.Perm A), p g ≠ g ∧ whole r (p 3) ∧
      ∀ i j, (∑ s ∈ univ.erase r, v s i j) + v r i (p j) ≤
        (∑ s ∈ univ.erase r, v s i i) + v r i (p i) := by
  classical
  let e : Equiv.Perm A := Equiv.swap 0 g
  have zero : e 0 = g := Equiv.swap_apply_left ..
  have atg : e g = 0 := Equiv.swap_apply_right ..
  have three : e 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) g3.symm
  have twice (i : A) : e (e i) = i := Equiv.swap_apply_self ..
  let w := fun (r i j : A) => v r (e i) (e j)
  let full := fun (r i : A) => whole r (e i)
  have absent' (r : A) : ¬ full r 0 := by simpa [full,zero] using absent r
  have have3 (r : A) : full r 3 := by simpa [full,three] using cutter r
  have wh2 (r : A) : full r 1 ∨ full r 2 := by
    obtain ⟨i,off,hi⟩ := more r
    have notg : i ≠ g := fun h => absent r (h ▸ hi)
    have i3 : e i ≠ 3 := fun h => off (by simpa only [twice,three] using congrArg e h)
    have i0 : e i ≠ 0 := fun h => notg (by simpa only [twice,zero] using congrArg e h)
    have hw : full r (e i) := by simpa [full,twice] using hi
    generalize h : e i = k at hw i3 i0
    fin_cases k <;> simp_all
  have inc (r k : A) (no : ¬full r k) :
      ∃ i, i ≠ 3 ∧ i ≠ k ∧ Accept (w r) i k := by
    obtain ⟨i,i3,ik,ok⟩ := incoming r (e k) no
    refine ⟨e i,fun h => i3 (by simpa only [twice,three] using congrArg e h),
       fun h => ik (by simpa only [twice] using congrArg e h),?_⟩
    intro j other
    change v r (e (e i)) (e j) ≤ v r (e (e i)) (e k)
    rw [twice]
    apply ok (e j)
    intro eq
    apply other
    simpa only [twice] using congrArg e eq
  obtain ⟨r,p,bij,mov,kept,ok⟩ := FourRotation.four w full
    (fun r i j => ef r _ _) absent' wh2 have3 inc
    (fun r k h j => by simpa [w,three] using equal r _ h (e j))
  let b := Equiv.ofBijective p ⟨injective_of_assignment bij,
    fun j => ⟨(bij j).choose,(bij j).choose_spec.1⟩⟩
  let q := e.trans (b.trans e)
  refine ⟨r,q,?_,?_,?_⟩
  · change e (p (e g)) ≠ g
    intro bad
    apply mov
    simpa only [twice,atg] using congrArg e bad
  · change whole r (e (p (e 3)))
    simpa only [three] using kept
  · intro i j
    simpa only [q,Equiv.trans_apply,Equiv.ofBijective_apply,b,w,twice] using ok (e i) (e j)
end AzizMackenzie.FourCommon

