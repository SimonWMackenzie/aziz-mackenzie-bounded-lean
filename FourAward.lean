import Mathlib

/-! The allocation of two contested labels to the three four-agent Core
noncutters. All inputs in this file are values of the actual retained
suffixes or whole labels, as seen after processing the runner-up marks. -/
namespace AzizMackenzie.FourAward
abbrev I := Fin 3
abbrev A := Fin 4

structure Contest (v : I → A → ℝ) (t : I → ℝ) (k : A) where
  winner : I
  second : I
  distinct : winner ≠ second
  winFloor : t winner ≤ v winner k
  secondEq : v second k = t second
  others : ∀ i, i ≠ winner → v i k ≤ t i

def SplitWinners (v : I → A → ℝ) (t : I → ℝ) (x y : I) (a b : I) : Prop :=
  a ≠ b ∧ t a ≤ v a 0 ∧ t b ≤ v b 1 ∧
  (x = a ∨ (x = b ∧ v x 0 ≤ v x 1)) ∧
  (y = b ∨ (y = a ∧ v y 1 ≤ v y 0))

theorem choose_contested (v : I → A → ℝ) (t : I → ℝ)
    (c : Contest v t 0) (d : Contest v t 1) :
    ∃ a b, SplitWinners v t c.winner d.winner a b := by
  by_cases same : c.winner = d.winner
  · by_cases pref : v c.winner 1 ≤ v c.winner 0
    · exact ⟨c.winner,d.second,by simpa only [same] using d.distinct,c.winFloor,d.secondEq.ge,
        Or.inl rfl,Or.inr ⟨same.symm,by simpa only [←same] using pref⟩⟩
    · exact ⟨c.second,d.winner,by simpa only [←same] using c.distinct.symm,
        c.secondEq.ge,d.winFloor,Or.inr ⟨same,le_of_not_ge pref⟩,Or.inl rfl⟩
  · exact ⟨c.winner,d.winner,same,c.winFloor,d.winFloor,Or.inl rfl,Or.inl rfl⟩

def placement (a b : I) (keepTwo : Bool) (i : A) : A :=
  if i = a.castSucc then 0 else if i = b.castSucc then 1 else
    if i = 3 then if keepTwo then 3 else 2 else if keepTwo then 2 else 3

private theorem is_assignment : ∀ (a b : I), a ≠ b → ∀ keepTwo : Bool,
    ∀ j : A, ∃! i, placement a b keepTwo i = j := by unfold ExistsUnique; decide

private theorem remains : ∀ (a b : I), a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧
    ∀ i : I, i = a ∨ i = b ∨ i = c := by decide

/-- Envy-freeness of all four agents in the two-contest branch, with the
cutter guaranteed a whole. The constructed map gives each physical label to
exactly one recipient. -/
theorem two_allocated (v : A → A → ℝ) (t : I → ℝ)
    (c : Contest (fun i => v i.castSucc) t 0)
    (d : Contest (fun i => v i.castSucc) t 1)
    (fallback : ∀ i : I, t i = max (v i.castSucc 2) (v i.castSucc 3))
    (cutter : ∀ j, v 3 j ≤ v 3 2) (equal : v 3 2 = v 3 3) :
    ∃ p : A → A, (∀ j, ∃! i, p i = j) ∧ (p 3 = 2 ∨ p 3 = 3) ∧
      (p c.winner.castSucc = 0 ∨ p c.winner.castSucc = 1) ∧
      (p d.winner.castSucc = 0 ∨ p d.winner.castSucc = 1) ∧
      (∀ i j, v i j ≤ v i (p i)) := by
  classical
  obtain ⟨a,b,ab,ha,hb,wx,wy⟩ := choose_contested _ t c d
  obtain ⟨z,za,zb,all⟩ := remains a b ab
  let q : Bool := decide (v z.castSucc 3 ≤ v z.castSucc 2)
  let p := placement a b q
  have a3 : a.castSucc ≠ (3:A) := by fin_cases a <;> decide
  have b3 : b.castSucc ≠ (3:A) := by fin_cases b <;> decide
  have z3 : z.castSucc ≠ (3:A) := by fin_cases z <;> decide
  have pa : p a.castSucc = 0 := by simp [p,placement]
  have pb : p b.castSucc = 1 := by simp [p,placement,ab.symm]
  have cutterMove : p 3 = 2 ∨ p 3 = 3 := by
    cases eq : q <;> simp [p,placement,a3.symm,b3.symm,eq]
  have pz : v z.castSucc (p z.castSucc) = t z := by
    rw [fallback]
    by_cases prefer : v z.castSucc 3 ≤ v z.castSucc 2
    · simp [p,placement,q,za,zb,z3,prefer,max_eq_left prefer]
    · simp [p,placement,q,za,zb,z3,prefer,max_eq_right (le_of_not_ge prefer)]
  have floor : ∀ i : I, t i ≤ v i.castSucc (p i.castSucc) := by
    intro i
    rcases all i with rfl|rfl|rfl
    · simpa only [pa] using ha
    · simpa only [pb] using hb
    · exact pz.ge
  have win0 : v c.winner.castSucc 0 ≤ v c.winner.castSucc (p c.winner.castSucc) := by
    rcases wx with h | ⟨h,le⟩
    · rw [h,pa]
    · simpa only [h,pb] using le
  have win1 : v d.winner.castSucc 1 ≤ v d.winner.castSucc (p d.winner.castSucc) := by
    rcases wy with h | ⟨h,le⟩
    · rw [h,pb]
    · simpa only [h,pa] using le
  refine ⟨p,is_assignment a b ab q,cutterMove,?_,?_,?_⟩
  · rcases wx with h | ⟨h,_⟩
    · exact Or.inl (by simpa only [h] using pa)
    · exact Or.inr (by simpa only [h] using pb)
  · rcases wy with h | ⟨h,_⟩
    · exact Or.inr (by simpa only [h] using pb)
    · exact Or.inl (by simpa only [h] using pa)
  intro i j
  by_cases endp : i = 3
  · subst i
    rcases cutterMove with h|h
    · rw [h]; exact cutter j
    · rw [h,←equal]; exact cutter j
  · have lt : i.val < 3 := by fin_cases i <;> simp_all
    let k : I := ⟨i.val,lt⟩
    have ek : k.castSucc = i := Fin.ext rfl
    rw [←ek]
    fin_cases j
    · by_cases wc : k = c.winner
      · simpa only [wc] using win0
      · exact (c.others k wc).trans (floor k)
    · by_cases wd : k = d.winner
      · simpa only [wd] using win1
      · exact (d.others k wd).trans (floor k)
    · exact (le_max_left _ _).trans ((fallback k).ge.trans (floor k))
    · exact (le_max_right _ _).trans ((fallback k).ge.trans (floor k))

private theorem complete_three : ∀ x y z : A, x ≠ y → x ≠ z → y ≠ z →
    ∃ l : A, (l ≠ x ∧ l ≠ y ∧ l ≠ z) ∧
      ∀ j : A, ∃! i : A, (![x,y,z,l] : A → A) i = j := by
  unfold ExistsUnique
  decide +kernel

theorem extend_allocation (use : I → A) (inj : Function.Injective use) :
    ∃ (p : A → A), (∀ j, ∃! i, p i = j) ∧
      (∀ i : I, p i.castSucc = use i) ∧ ∀ i : I, p 3 ≠ use i := by
  obtain ⟨l,⟨h0,h1,h2⟩,bij⟩ := complete_three (use 0) (use 1) (use 2)
    (fun h => (by decide : (0:I) ≠ 1) (inj h))
    (fun h => (by decide : (0:I) ≠ 2) (inj h))
    (fun h => (by decide : (1:I) ≠ 2) (inj h))
  refine ⟨![use 0,use 1,use 2,l],bij,?_,?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i
    change l ≠ use i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- When the noncutter favorites differ every recipient, including the
cutter, receives a largest-valued full label. -/
theorem direct_allocated (v : A → A → ℝ) (f : I → A) (inj : Function.Injective f)
    (choice : ∀ (i : I) j, v i.castSucc j ≤ v i.castSucc (f i))
    (cutter : ∀ j k, v 3 j ≤ v 3 k) :
    ∃ p : A → A, (∀ j, ∃! i, p i = j) ∧ ∀ i j, v i j ≤ v i (p i) := by
  obtain ⟨p,h,pu,_⟩ := extend_allocation f inj
  refine ⟨p,h,fun i j => ?_⟩
  by_cases c : i = 3
  · subst i; exact cutter _ _
  · have lt : i.val < 3 := by fin_cases i <;> simp_all
    let k : I := ⟨i.val,lt⟩
    have ek : k.castSucc = i := Fin.ext rfl
    rw [←ek,pu]
    exact choice k j

/-- In a single contest the two losing noncutters have distinct fallback
labels. They receive those in full, and the remaining whole goes to the
cutter. Label zero is the only contested one. -/
theorem one_allocated (v : A → A → ℝ) (f : I → A)
    (whole : ∀ i, f i ≠ 0)
    (choice : ∀ (i : I) j, j ≠ 0 → v i.castSucc j ≤ v i.castSucc (f i))
    (c : Contest (fun i => v i.castSucc) (fun i => v i.castSucc (f i)) 0)
    (fallbacks : ∀ i j : I, i ≠ c.winner → j ≠ c.winner → i ≠ j → f i ≠ f j)
    (cutter : ∀ j k : A, k ≠ 0 → v 3 j ≤ v 3 k) :
    ∃ p : A → A, (∀ j, ∃! i, p i = j) ∧ p 3 ≠ 0 ∧
      ∀ i j, v i j ≤ v i (p i) := by
  classical
  let use : I → A := fun i => if i = c.winner then 0 else f i
  have inj : Function.Injective use := by
    intro i j eq
    by_contra dif
    by_cases a : i = c.winner <;> by_cases b : j = c.winner
    · exact dif (a.trans b.symm)
    · exact whole j (by simpa [use,a,b] using eq.symm)
    · exact whole i (by simpa [use,a,b] using eq)
    · exact fallbacks i j a b dif (by simpa [use,a,b] using eq)
  obtain ⟨p,bij,pu,unused⟩ := extend_allocation use inj
  have c3 : p 3 ≠ 0 := by simpa [use] using unused c.winner
  refine ⟨p,bij,c3,fun i j => ?_⟩
  by_cases endp : i = 3
  · subst i; exact cutter _ _ c3
  · have lt : i.val < 3 := by fin_cases i <;> simp_all
    let k : I := ⟨i.val,lt⟩
    have ek : k.castSucc = i := Fin.ext rfl
    rw [←ek,pu]
    by_cases wk : k = c.winner
    · rw [show use k = 0 by simp [use,wk]]
      by_cases jj : j = 0
      · simp [jj]
      · exact (choice k j jj).trans (by simpa only [wk] using c.winFloor)
    · rw [show use k = f k by simp [use,wk]]
      by_cases jj : j = 0
      · simpa only [jj] using c.others k wk
      · exact choice k j jj

end AzizMackenzie.FourAward

