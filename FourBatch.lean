import FourCommon
import FourScan

/-! Select at most one correction among four snapshots, sufficient for
two distinct cutter dominations after a fifth shrinking call. -/
namespace AzizMackenzie.FourBatch
open Finset FourSupport
abbrev A := Fin 4

def adjusted (v : A → A → A → ℝ) (r : A) (p : A → A) (t i j : A) :=
  if t=r then v t i (p j) else v t i j
def total (v : A → A → A → ℝ) (r : A) (p : A → A) (i j : A) :=
  ∑ t, adjusted v r p t i j

theorem total_eq (v : A → A → A → ℝ) (r : A) (p : A → A) (i j : A) :
    total v r p i j = (∑ t ∈ univ.erase r, v t i j) + v r i (p j) := by
  have del : (∑ t ∈ univ.erase r, adjusted v r p t i j) =
       ∑ t ∈ univ.erase r, v t i j := by
    apply sum_congr rfl
    intro t ht
    simp [adjusted,(mem_erase.mp ht).1]
  unfold total
  rw [←add_sum_erase (s := univ) (f := fun t => adjusted v r p t i j) (mem_univ r),del]
  simp [adjusted,add_comm]

theorem total_id (v : A → A → A → ℝ) (r i j : A) :
    total v r id i j = ∑ t, v t i j := by simp [total,adjusted]

def Good (v : A → A → A → ℝ) (whole : A → A → Prop) (u : ℝ) (r : A) (p : A → A) : Prop :=
  whole r (p 3) ∧ (∀ i j, total v r p i j ≤ total v r p i i) ∧
    ∃ a b : A, a ≠ b ∧ a ≠ 3 ∧ b ≠ 3 ∧
      u ≤ 2*(total v r p 3 3-total v r p 3 a) ∧ u ≤ 2*(total v r p 3 3-total v r p 3 b)

private theorem charge (w : A → A → ℝ) (u : ℝ) (j r : A)
    (noenvy : ∀ t, w t j ≤ w t 3) (significant : u ≤ 2*(w r 3-w r j)) :
    u ≤ 2*((∑ t, w t 3)-(∑ t, w t j)) := by
  have cover := single_le_sum (s := univ) (f := fun t => w t 3 - w t j)
    (fun t _ => sub_nonneg.mpr (noenvy t)) (mem_univ r)
  rw [sum_sub_distrib] at cover
  linarith

theorem feasible (v : A → A → A → ℝ) (whole : A → A → Prop) (u : ℝ)
    (sig : A → A) (ef : ∀ t i j, v t i j ≤ v t i i) (cutter : ∀ r, whole r 3)
    (more : ∀ r, ∃ i, i ≠ 3 ∧ whole r i)
    (incoming : ∀ r k, ¬whole r k → ∃ i, i ≠ 3 ∧ i ≠ k ∧ Accept (v r) i k)
    (equal : ∀ r k, whole r k → ∀ j, v r 3 j ≤ v r 3 k)
    (sgap : ∀ t, u ≤ 2*(v t 3 3-v t 3 (sig t)))
    (spart : 0 < u → ∀ t, ¬whole t (sig t)) :
    ∃ (r : A) (p : Equiv.Perm A), Good v whole u r p := by
  classical
  have old (i j : A) : (∑ t, v t i j) ≤ ∑ t, v t i i :=
    sum_le_sum (fun t _ => ef t i j)
  have baseline (a b : A) (ab : a ≠ b) (a3 : a ≠ 3) (b3 : b ≠ 3)
      (ha : u ≤ 2*((∑ t, v t 3 3)-(∑ t, v t 3 a)))
      (hb : u ≤ 2*((∑ t, v t 3 3)-(∑ t, v t 3 b))) :
      ∃ (r : A) (p : Equiv.Perm A), Good v whole u r p := by
    refine ⟨0,Equiv.refl _,cutter 0,?_,a,b,ab,a3,b3,?_,?_⟩
    · intro i j
      change total v 0 id i j ≤ total v 0 id i i
      simpa only [total_id] using old i j
    · change u ≤ 2*(total v 0 id 3 3-total v 0 id 3 a)
      simpa only [total_id] using ha
    · change u ≤ 2*(total v 0 id 3 3-total v 0 id 3 b)
      simpa only [total_id] using hb
  by_cases positive : 0 < u
  · have off (r : A) : sig r ≠ 3 := fun h => spart positive r (h ▸ cutter r)
    have credit (r : A) := charge (fun t => v t 3) u (sig r) r
      (fun t => ef t 3 (sig r)) (sgap r)
    by_cases same : ∀ t, sig t = sig 0
    · let g := sig 0
      have untrim (t : A) : ¬ whole t g := by simpa only [same t] using spart positive t
      obtain ⟨r,p,moved,kept,fair⟩ := FourCommon.reassign v whole g (off 0) untrim ef
        cutter more incoming equal
      let j := p.symm g
      have gets : p j = g := p.apply_symm_apply _
      have jg : j ≠ g := fun e => moved (e ▸ gets)
      have j3 : j ≠ 3 := by
        intro e
        apply untrim r
        simpa only [←gets,e] using kept
      obtain ⟨t,tr⟩ := exists_ne r
      have pay (a : A) (s : A) (room : u ≤ 2*(adjusted v r p s 3 3-adjusted v r p s 3 a)) :
          u ≤ 2*(total v r p 3 3-total v r p 3 a) := by
        apply charge (fun t => adjusted v r p t 3) u a s _ room
        intro q
        by_cases eq : q=r
        · subst q; simpa only [adjusted,if_pos rfl] using equal r _ kept (p a)
        · simpa only [adjusted,if_neg eq] using ef q 3 a
      have fullness := le_antisymm (ef r 3 (p 3)) (equal r _ kept 3)
      refine ⟨r,p,kept,?_,g,j,jg.symm,off 0,j3,?_,?_⟩
      · intro i k
        simpa only [total_eq] using fair i k
      · apply pay g t
        simpa only [adjusted,if_neg tr,same t] using sgap t
      · apply pay j r
        simpa only [adjusted,if_pos rfl,gets,fullness,same r] using sgap r
    · push Not at same
      obtain ⟨t,ne⟩ := same
      exact baseline (sig t) (sig 0) ne (off t) (off 0) (credit t) (credit 0)
  · apply baseline 0 1 (by decide) (by decide) (by decide)
    · linarith [old 3 0]
    · linarith [old 3 1]

noncomputable def choose (v : A → A → A → ℝ) (whole : A → A → Prop) (u : ℝ)
    (suggested : Option FourScan.Candidate) : FourScan.Candidate := by
  classical
  let idRow : FourScan.Candidate := (0,FourScan.asTuple id)
  let options := suggested.toList ++ idRow :: FourScan.allCandidates
  let ans := options.find? (fun c => decide (FourScan.distinct c.2 = true ∧
      Good v whole u c.1 (FourScan.asFun c.2)))
  exact ans.getD idRow

theorem choose_ok (v : A → A → A → ℝ) (whole : A → A → Prop) (u : ℝ)
    (suggested : Option FourScan.Candidate)
    (exists_good : ∃ (r : A) (p : Equiv.Perm A), Good v whole u r p) :
    let c := choose v whole u suggested
    FourScan.distinct c.2 = true ∧ Good v whole u c.1 (FourScan.asFun c.2) := by
  classical
  obtain ⟨r,p,good⟩ := exists_good
  have bij (j : A) : ∃! i, p i = j := ⟨p.symm j,p.apply_symm_apply _,fun i hi =>
    p.injective (hi.trans (p.apply_symm_apply j).symm)⟩
  have distinct := FourScan.tuple_distinct p bij
  let c : FourScan.Candidate := (r,FourScan.asTuple p)
  have member : c ∈ FourScan.allCandidates := by
    apply List.mem_flatMap.mpr
    refine ⟨r,?_,List.mem_map.mpr ⟨_,FourScan.listed _ distinct,rfl⟩⟩
    fin_cases r <;> decide
  have yes : FourScan.distinct c.2 = true ∧ Good v whole u c.1 (FourScan.asFun c.2) := by
    simpa [c,FourScan.asFun_tuple] using And.intro distinct good
  let idRow : FourScan.Candidate := (0,FourScan.asTuple id)
  let options := suggested.toList ++ idRow :: FourScan.allCandidates
  have hm : c ∈ options := List.mem_append_right _ (List.mem_cons_of_mem _ member)
  let pred := fun (z : FourScan.Candidate) => decide (FourScan.distinct z.2 = true ∧ Good v whole u z.1 (FourScan.asFun z.2))
  change (fun z : FourScan.Candidate => FourScan.distinct z.2 = true ∧ Good v whole u z.1 (FourScan.asFun z.2)) ((options.find? pred).getD idRow)
  cases h : options.find? (fun z => decide (FourScan.distinct z.2 = true ∧
      Good v whole u z.1 (FourScan.asFun z.2))) with
  | none =>
    have no := List.find?_eq_none.mp h _ hm
    simp [yes] at no
  | some z =>
    change options.find? pred = some z at h
    simpa [h,pred] using (show pred z = true from List.find?_some h)
end AzizMackenzie.FourBatch


