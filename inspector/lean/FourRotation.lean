import FourSupport

/-! Reallocation of an arbitrary four-agent snapshot with the designated
recipient 0 and cutter 3. The second trimmed label need not have the same
holder across the four snapshots. -/
namespace AzizMackenzie.FourRotation
open FourSupport
abbrev A := Fin 4

def Reassign (v : A → A → ℝ) (whole : A → Prop) : Prop :=
  ∃ p : A → A, (∀ j, ∃! i, p i = j) ∧ p 0 ≠ 0 ∧ whole (p 3) ∧
    ∀ i, p i = i ∨ Accept v i (p i)

/-- Reindex a runner-up's physical-label comparison by current recipients. -/
theorem incoming_from_trimmer (v : A → A → ℝ) (p : A → A)
    (bij : ∀ j, ∃! i, p i = j) (owner label : A) (owns : p owner = label)
    (support : ∃ i, BestOther v p i label) :
    ∃ i, i ≠ 3 ∧ i ≠ owner ∧ Accept (fun i j => v i (p j)) i owner := by
  obtain ⟨i,external,best⟩ := support
  refine ⟨i.castSucc,by fin_cases i <;> decide,?_,?_⟩
  · intro eq
    exact external ((congrArg p eq).trans owns)
  · intro j ne
    change v i.castSucc (p j) ≤ v i.castSucc (p owner)
    rw [owns]
    exact best _ (fun h => ne (injective_of_assignment bij h))

private theorem when_two_whole (v : A → A → ℝ) (whole : A → Prop)
    (absent : ¬ whole 0) (at2 : whole 2) (at3 : whole 3)
    (incoming : ∀ k, ¬ whole k → ∃ i, i ≠ 3 ∧ i ≠ k ∧ Accept v i k)
    (equal : ∀ k, whole k → Accept v 3 k) : Reassign v whole := by
  obtain ⟨i,i3,i0,s0⟩ := incoming 0 absent
  have h0 : Accept v 1 0 ∨ Accept v 2 0 := by fin_cases i <;> simp_all
  classical
  by_cases at1 : whole 1
  · obtain ⟨p,bij,change,safe,ok⟩ :=
      normalized_rotation v false h0 (equal _ at1) (equal _ at2)
    refine ⟨p,bij,change,?_,ok⟩
    generalize h : p 3 = c at *
    fin_cases c <;> simp_all
  · obtain ⟨j,j3,j1,s1⟩ := incoming 1 at1
    have h1 : Accept v 0 1 ∨ Accept v 2 1 := by fin_cases j <;> simp_all
    obtain ⟨p,bij,change,safe,ok⟩ :=
      normalized_rotation v true h0 h1 (equal _ at2)
    refine ⟨p,bij,change,?_,ok⟩
    generalize h : p 3 = c at *
    fin_cases c <;> simp_all

private def flip : Equiv.Perm A := Equiv.swap 1 2
@[simp] private theorem flip_twice (i : A) : flip (flip i) = i := Equiv.swap_apply_self ..
@[simp] private theorem flip_zero : flip 0 = 0 := by decide +kernel
@[simp] private theorem flip_one : flip 1 = 2 := by decide +kernel
@[simp] private theorem flip_two : flip 2 = 1 := by decide +kernel
@[simp] private theorem flip_three : flip 3 = 3 := by decide +kernel

private theorem accept_flip (v : A → A → ℝ) (i j : A) :
    Accept (fun a b => v (flip a) (flip b)) i j ↔ Accept v (flip i) (flip j) := by
  constructor
  · intro h k ne
    have neq : flip k ≠ i := by
      intro e
      apply ne
      simpa only [flip_twice] using congrArg flip e
    simpa only [flip_twice] using h (flip k) neq
  · intro h k ne
    exact h (flip k) (fun e => ne (flip.injective e))

theorem reassign (v : A → A → ℝ) (whole : A → Prop)
    (absent : ¬ whole 0) (more : whole 1 ∨ whole 2) (cutter : whole 3)
    (incoming : ∀ k, ¬ whole k → ∃ i, i ≠ 3 ∧ i ≠ k ∧ Accept v i k)
    (equal : ∀ k, whole k → Accept v 3 k) : Reassign v whole := by
  rcases more with h1 | h2
  · let w := fun i j => v (flip i) (flip j)
    let full := fun i => whole (flip i)
    have in' (k : A) (hn : ¬ full k) : ∃ i, i ≠ 3 ∧ i ≠ k ∧ Accept w i k := by
      obtain ⟨i,i3,ne,ok⟩ := incoming (flip k) hn
      refine ⟨flip i,?_,?_,(accept_flip _ _ _).2 ?_⟩
      · intro e
        apply i3
        simpa only [flip_twice,flip_three] using congrArg flip e
      · intro e
        apply ne
        simpa only [flip_twice] using congrArg flip e
      · simpa only [flip_twice] using ok
    have eq' (k : A) (hk : full k) : Accept w 3 k := by
      apply (accept_flip _ _ _).2
      simpa only [flip_three] using equal (flip k) hk
    obtain ⟨p,bij,moved,kept,ok⟩ := when_two_whole w full (by simpa [full] using absent)
      (by simpa [full] using h1) (by simpa [full] using cutter) in' eq'
    let e : Equiv.Perm A := Equiv.ofBijective p ⟨injective_of_assignment bij,
      fun j => ⟨(bij j).choose,(bij j).choose_spec.1⟩⟩
    let q := flip.trans (e.trans flip)
    refine ⟨q,?_,?_,?_,?_⟩
    · intro j
      exact ⟨q.symm j,q.apply_symm_apply _,fun i hi =>
        q.injective (hi.trans (q.apply_symm_apply _).symm)⟩
    · change flip (p (flip 0)) ≠ _
      intro h
      apply moved
      simpa only [flip_zero,flip_twice] using congrArg flip h
    · change whole (flip (p (flip 3)))
      simpa only [flip_three] using kept
    · intro i
      change flip (p (flip i)) = i ∨ Accept v i (flip (p (flip i)))
      rcases ok (flip i) with same|safe
      · left
        simpa only [flip_twice] using congrArg flip same
      · right
        simpa only [flip_twice] using ((accept_flip _ _ _).1 safe)
  · exact when_two_whole v whole absent h2 cutter incoming equal

/-- Package four potentially different contest patterns into the concrete
row and physical permutation used in the historical five-call argument. -/
theorem four (v : A → A → A → ℝ) (whole : A → A → Prop)
    (ef : ∀ r i j, v r i j ≤ v r i i)
    (absent : ∀ r, ¬ whole r 0) (more : ∀ r, whole r 1 ∨ whole r 2)
    (cutter : ∀ r, whole r 3)
    (external : ∀ r k, ¬ whole r k → ∃ i, i ≠ 3 ∧ i ≠ k ∧ Accept (v r) i k)
    (equal : ∀ r k, whole r k → ∀ j, v r 3 j ≤ v r 3 k) :
    ∃ (r : A) (p : A → A), (∀ j, ∃! i, p i = j) ∧ p 0 ≠ 0 ∧ whole r (p 3) ∧
      ∀ i j, (∑ s ∈ Finset.univ.erase r, v s i j) + v r i (p j) ≤
        (∑ s ∈ Finset.univ.erase r, v s i i) + v r i (p i) := by
  apply FourCorrection.reallocate_four v whole ef (fun r j k hk => equal r k hk j)
  intro r
  exact reassign _ _ (absent r) (more r) (cutter r) (external r)
    (fun k hk j _ => equal r k hk j)
end AzizMackenzie.FourRotation

