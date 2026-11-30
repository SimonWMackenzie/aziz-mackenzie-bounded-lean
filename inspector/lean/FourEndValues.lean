import FourFinishChoice

import FourTerminalGrid

/-! The actual recipients in the three endgames and their pairwise
preferences, using the values of the final queried pieces. -/
namespace AzizMackenzie.FourEndValues
open Target FourStage FourTerminalGrid FourFinishChoice
abbrev A := Fin 4
abbrev Table := List (Physical.Cell 4)
abbrev Rule := FourFinishChoice.Rule

def counts : Rule → ℕ | .one => 1 | .pair => 2 | .ordered => 4

noncomputable def blocks (p : Equiv.Perm A) (ls : List Table) (i j : A) := Physical.amount (p i) (read ls j)

def pair0 : Equiv.Perm A := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
def pair1 : Equiv.Perm A := pair0.trans (Equiv.swap 0 1)

noncomputable def select (rule : Rule) (p : Equiv.Perm A) (ls : List Table) : Equiv.Perm A :=
  match rule with
  | .one => Equiv.swap 0 3
  | .pair => if blocks p ls 3 1 ≤ blocks p ls 3 0 then pair1 else pair0
  | .ordered => roles (draft (blocks p ls) (FourScan.asTuple id))

def Safe (d : A → A → Prop) (z : A → A → ℝ) (q : Equiv.Perm A) :=
  ∀ i j, d i j ∨ z i (q j) ≤ z i (q i)

def permits (d : A → A → Prop) : Rule → Prop
  | .pair => d 0 2 ∧ d 0 3 ∧ d 1 2 ∧ d 1 3
  | .one => d 0 3 ∧ d 1 3 ∧ d 2 3
  | .ordered => d 1 0 ∧ d 2 0 ∧ d 2 1

theorem one_values (d : A → A → Prop) (z : A → A → ℝ) (allow : permits d .one)
    (outside : ∀ i j, j ≠ 0 → z i j = 0) (pos : ∀ i j, 0 ≤ z i j) :
    Safe d z (Equiv.swap 0 3) := by
  have table : ∀ j : A, Equiv.swap (0:A) 3 j = (![3,1,2,0] : A → A) j := by decide +kernel
  obtain ⟨a,b,c⟩ := allow
  intro i j
  simp only [table]
  fin_cases i <;> fin_cases j <;> first | exact Or.inl a | exact Or.inl b | exact Or.inl c |
    apply Or.inr; first | exact le_rfl | rw [outside _ _ (by decide)]; exact pos _ _

theorem pair_values (d : A → A → Prop) (z : A → A → ℝ) (allow : permits d .pair)
    (outside : ∀ i j, 2 ≤ j.val → z i j = 0) (pos : ∀ i j, 0 ≤ z i j)
    (equal : z 2 0 = z 2 1) :
    Safe d z (if z 3 1 ≤ z 3 0 then pair1 else pair0) := by
  obtain ⟨a,b,c,d'⟩ := allow
  have right : ∀ j : A, pair1 j = (![2,3,1,0] : A → A) j := by decide +kernel
  have left : ∀ j : A, pair0 j = (![2,3,0,1] : A → A) j := by decide +kernel
  intro i j
  by_cases h : z 3 1 ≤ z 3 0
  · simp only [if_pos h,right]
    fin_cases i <;> fin_cases j
    · exact Or.inr le_rfl
    · exact Or.inr ((outside _ 3 (by decide)).le.trans (pos _ _))
    · exact Or.inl a
    · exact Or.inl b
    · exact Or.inr ((outside _ 2 (by decide)).le.trans (pos _ _))
    · exact Or.inr le_rfl
    · exact Or.inl c
    · exact Or.inl d'
    · exact Or.inr ((outside _ 2 (by decide)).le.trans (pos _ _))
    · exact Or.inr ((outside _ 3 (by decide)).le.trans (pos _ _))
    · exact Or.inr le_rfl
    · exact Or.inr equal.le
    · exact Or.inr ((outside _ 2 (by decide)).le.trans (pos _ _))
    · exact Or.inr ((outside _ 3 (by decide)).le.trans (pos _ _))
    · exact Or.inr h
    · exact Or.inr le_rfl
  · simp only [if_neg h,left]
    fin_cases i <;> fin_cases j
    · exact Or.inr le_rfl
    · exact Or.inr ((outside _ 3 (by decide)).le.trans (pos _ _))
    · exact Or.inl a
    · exact Or.inl b
    · exact Or.inr ((outside _ 2 (by decide)).le.trans (pos _ _))
    · exact Or.inr le_rfl
    · exact Or.inl c
    · exact Or.inl d'
    · exact Or.inr ((outside _ 2 (by decide)).le.trans (pos _ _))
    · exact Or.inr ((outside _ 3 (by decide)).le.trans (pos _ _))
    · exact Or.inr le_rfl
    · exact Or.inr equal.ge
    · exact Or.inr ((outside _ 2 (by decide)).le.trans (pos _ _))
    · exact Or.inr ((outside _ 3 (by decide)).le.trans (pos _ _))
    · exact Or.inr (le_of_not_ge h)
    · exact Or.inr le_rfl

theorem ordered_values (d : A → A → Prop) (z : A → A → ℝ) (allow : permits d .ordered)
    (p : Equiv.Perm A) (g : FourOrder.Greedy z 4 p) (cut : ∀ j k, z 3 j = z 3 k) : Safe d z p := by
  obtain ⟨ba,ca,cb⟩ := allow
  intro i j
  by_cases b : i ≤ j
  · exact Or.inr (g i i.isLt j b)
  · by_cases e : i = 3
    · subst i; exact Or.inr (cut _ _).le
    · apply Or.inl; fin_cases i <;> fin_cases j <;> simp_all

def cutter (p : Equiv.Perm A) : Rule → A | .pair => p 2 | _ => p 3

theorem safe (P : Profile 4) (d : A → A → Prop) (rule : Rule) (p : Equiv.Perm A)
    (xs : Table) (ls : List Table) (len : ls.length = counts rule) (t : ℝ)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (cutter p rule) t xs ls)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends)) (allow : permits d rule) :
    Safe d (blocks p ls) (select rule p ls) := by
  have pos (i j : A) : 0 ≤ blocks p ls i j := by
    obtain ⟨v,o⟩ := read_valid P _ _ _ _ chain ord j
    rw [blocks,FourSets.same_mass P _ _ v o]
    exact MeasureTheory.measureReal_nonneg
  have nilAt (i j : A) (large : ls.length ≤ j.val) : blocks p ls i j = 0 := by
    simp [blocks,FourTerminalGrid.read,not_lt.mpr large,Physical.amount]
  cases rule with
  | one =>
    apply one_values _ _ allow _ pos
    intro i j hj
    apply nilAt
    rw [len]
    fin_cases j <;> simp_all [counts]
  | pair =>
    apply pair_values _ _ allow (fun i j h => nilAt i j (len ▸ h)) pos
    exact (every P _ _ _ _ chain ord 0 (by rw [len]; decide)).trans
      (every P _ _ _ _ chain ord 1 (by rw [len]; decide)).symm
  | ordered =>
    apply ordered_values _ _ allow _ (draft_ok _ _).2
    intro j k
    exact (every P _ _ _ _ chain ord j (by rw [len]; exact j.isLt)).trans
      (every P _ _ _ _ chain ord k (by rw [len]; exact k.isLt)).symm
end AzizMackenzie.FourEndValues




