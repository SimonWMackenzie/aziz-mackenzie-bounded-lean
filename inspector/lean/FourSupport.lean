import FourAward
import FourCorrection

/-! Turn the actual rightmost and runner-up awards into acceptable incoming
edges for the cycle that changes the recipient of the significant piece. -/
namespace AzizMackenzie.FourSupport
open Finset
abbrev A := Fin 4
abbrev I := Fin 3

def BestOther (v : A → A → ℝ) (p : A → A) (i : I) (label : A) : Prop :=
  p i.castSucc ≠ label ∧ ∀ k, k ≠ p i.castSucc → v i.castSucc k ≤ v i.castSucc label

theorem injective_of_assignment {p : A → A} (bij : ∀ j, ∃! i, p i = j) :
    Function.Injective p := by
  intro a b h
  obtain ⟨k,_,only⟩ := bij (p b)
  exact (only a h).trans (only b rfl).symm

/-- One of the top two markers is external to the awarded piece. -/
private theorem external (v : A → A → ℝ) (t : I → ℝ) (label : A) (p : A → A)
    (inj : Function.Injective p) (c : FourAward.Contest (fun i => v i.castSucc) t label) :
    ∃ i : I, p i.castSucc ≠ label ∧ t i ≤ v i.castSucc label := by
  by_cases win : p c.winner.castSucc = label
  · refine ⟨c.second,?_,c.secondEq.ge⟩
    intro e
    have eq := inj (win.trans e.symm)
    exact c.distinct (Fin.castSucc_injective _ eq)
  · exact ⟨c.winner,win,c.winFloor⟩

theorem one (v : A → A → ℝ) (t : I → ℝ) (p : A → A)
    (bij : ∀ j, ∃! i, p i = j)
    (c : FourAward.Contest (fun i => v i.castSucc) t 0)
    (fallback : ∀ (i : I) k, k ≠ 0 → v i.castSucc k ≤ t i) :
    ∃ i, BestOther v p i 0 := by
  obtain ⟨i,ext,marked⟩ := external v t 0 p (injective_of_assignment bij) c
  refine ⟨i,ext,fun k _ => ?_⟩
  by_cases h : k = 0
  · simp [h]
  · exact (fallback i k h).trans marked

theorem two (v : A → A → ℝ) (t : I → ℝ) (p : A → A)
    (bij : ∀ j, ∃! i, p i = j)
    (c : FourAward.Contest (fun i => v i.castSucc) t 0)
    (d : FourAward.Contest (fun i => v i.castSucc) t 1)
    (fallback : ∀ (i : I) k, k ≠ 0 → k ≠ 1 → v i.castSucc k ≤ t i)
    (winner0 : p c.winner.castSucc = 0 ∨ p c.winner.castSucc = 1)
    (winner1 : p d.winner.castSucc = 0 ∨ p d.winner.castSucc = 1) :
    (∃ i, BestOther v p i 0) ∧ (∃ i, BestOther v p i 1) := by
  have support (label : A) (lab : label = 0 ∨ label = 1)
      (has : FourAward.Contest (fun i => v i.castSucc) t label) : ∃ i, BestOther v p i label := by
    obtain ⟨i,ext,marked⟩ := external v t label p (injective_of_assignment bij) has
    refine ⟨i,ext,?_⟩
    let contested := fun k : A => k = 0 ∨ k = 1
    let wins := fun k : A => (k = 0 ∧ i = c.winner) ∨ (k = 1 ∧ i = d.winner)
    apply FourCorrection.supporting_trimmer (target := t i) (contested := contested)
      (wins := wins) marked
    · intro k h
      exact fallback i k (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    · rintro k (rfl|rfl) high
      · exact Or.inl ⟨rfl, Classical.byContradiction (fun ne => (not_lt_of_ge (c.others i ne)) high)⟩
      · exact Or.inr ⟨rfl, Classical.byContradiction (fun ne => (not_lt_of_ge (d.others i ne)) high)⟩
    · rintro k (⟨_,h⟩|⟨_,h⟩)
      · simpa only [h] using winner0
      · simpa only [h] using winner1
    · rintro k (h0|h1) ne q (j0|j1) en <;> rcases lab with l0|l1 <;> simp_all
    · exact ext
  exact ⟨support 0 (Or.inl rfl) c,support 1 (Or.inr rfl) d⟩

/-- Preferences over recipients' actual holdings, with a move to oneself
allowed by the rotation definition independently of this relation. -/
def Accept (v : A → A → ℝ) (i j : A) : Prop :=
  ∀ k, k ≠ i → v i k ≤ v i j

private theorem outgoing (v : A → A → ℝ) (i : A) :
    ∃ j, j ≠ i ∧ Accept v i j := by
  have nonempty : (univ.erase i).Nonempty := by
    obtain ⟨j,h⟩ := exists_ne i
    exact ⟨j,mem_erase.mpr ⟨h,mem_univ j⟩⟩
  obtain ⟨j,hj,best⟩ := (univ.erase i).exists_max_image (v i) nonempty
  exact ⟨j,(mem_erase.mp hj).1, fun k hk => best _ (mem_erase.mpr ⟨hk,mem_univ k⟩)⟩

theorem normalized_rotation (v : A → A → ℝ) (double : Bool)
    (incoming0 : Accept v 1 0 ∨ Accept v 2 0)
    (at1 : if double then Accept v 0 1 ∨ Accept v 2 1 else Accept v 3 1)
    (whole : Accept v 3 2) : FourCorrection.Rotation (Accept v) double := by
  have o0 : Accept v 0 1 ∨ Accept v 0 2 ∨ Accept v 0 3 := by
    obtain ⟨j,h,k⟩ := outgoing v 0
    fin_cases j <;> simp_all
  have o1 : Accept v 1 0 ∨ Accept v 1 2 ∨ Accept v 1 3 := by
    obtain ⟨j,h,k⟩ := outgoing v 1
    fin_cases j <;> simp_all
  have o2 : Accept v 2 0 ∨ Accept v 2 1 ∨ Accept v 2 3 := by
    obtain ⟨j,h,k⟩ := outgoing v 2
    fin_cases j <;> simp_all
  cases double with
  | false => exact FourCorrection.rotate_one _ o0 o1 o2 incoming0 at1 whole
  | true => exact FourCorrection.rotate_two _ o0 o1 o2 incoming0 at1 whole
end AzizMackenzie.FourSupport

