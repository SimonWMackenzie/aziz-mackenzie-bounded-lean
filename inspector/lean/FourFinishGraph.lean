import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! The three branches of Algorithm 2 in Aziz--Mackenzie's four-agent
protocol (arXiv:1508.05143). An edge D i j means i dominates j.
The relation is directed. Its diagonal is irrelevant. -/

namespace AzizMackenzie.FourFinishGraph

abbrev Agent := Fin 4

def distinct (a b c d : Agent) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- Either two agents can leave the cake to the other two, or all can leave
it to a single agent, or the last agent cuts four equally valued pieces
and the first three choose in order. The earlier choices then come
from agents dominated by the later choosers. -/
def Finish (D : Agent → Agent → Prop) : Prop :=
  ∃ a b c d, distinct a b c d ∧
    ((D a c ∧ D a d ∧ D b c ∧ D b d) ∨
     (D a d ∧ D b d ∧ D c d) ∨
     (D b a ∧ D c a ∧ D c b))

/-- For any two different rivals, at least one is dominated. -/
def MissAtMostOne (D : Agent → Agent → Prop) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D i j ∨ D i k

private theorem cut_or_choose {D : Agent → Agent → Prop} (cover : MissAtMostOne D)
    {a b c d : Agent} (hd : distinct a b c d) (hac : D a c) (had : D a d)
    (hbc : ¬ D b c) : Finish D := by
  obtain ⟨hab, hac', had', hbc', hbd, hcd⟩ := hd
  have hba := (cover b c a hbc' hab.symm hac'.symm).resolve_left hbc
  have hbd' := (cover b c d hbc' hbd hcd).resolve_left hbc
  by_cases h : D c d
  · exact ⟨a, b, c, d, ⟨hab, hac', had', hbc', hbd, hcd⟩,
      Or.inr (Or.inl ⟨had, hbd', h⟩)⟩
  · have hca := (cover c d a hcd hac'.symm had'.symm).resolve_left h
    have hcb := (cover c d b hcd hbc'.symm hbd.symm).resolve_left h
    exact ⟨a,b,c,d, ⟨hab,hac',had',hbc',hbd,hcd⟩,
      Or.inr (Or.inr ⟨hba,hca,hcb⟩)⟩

private theorem classify_given {D : Agent → Agent → Prop} (cover : MissAtMostOne D)
    {a b c d : Agent} (hd : distinct a b c d) (hac : D a c) (had : D a d) :
    Finish D := by
  by_cases hbc : D b c
  · by_cases hbd : D b d
    · exact ⟨a,b,c,d,hd, Or.inl ⟨hac,had,hbc,hbd⟩⟩
    · obtain ⟨ab,ac,ad,bc,bd,cd⟩ := hd
      exact cut_or_choose cover (a:=a) (b:=b) (c:=d) (d:=c)
        ⟨ab,ad,ac,bd,bc,cd.symm⟩ had hac hbd
  · exact cut_or_choose cover hd hac had hbc

theorem classify {D : Agent → Agent → Prop} (cover : MissAtMostOne D) : Finish D := by
  by_cases h1 : D 0 1
  · rcases cover 0 2 3 (by decide) (by decide) (by decide) with h2 | h3
    · exact classify_given cover (a:=0) (b:=3) (c:=1) (d:=2) (by unfold distinct; decide) h1 h2
    · exact classify_given cover (a:=0) (b:=2) (c:=1) (d:=3) (by unfold distinct; decide) h1 h3
  · have h2 := (cover 0 1 2 (by decide) (by decide) (by decide)).resolve_left h1
    have h3 := (cover 0 1 3 (by decide) (by decide) (by decide)).resolve_left h1
    exact classify_given cover (a:=0) (b:=1) (c:=2) (d:=3) (by unfold distinct; decide) h2 h3

/-- In particular the hypothesis of Algorithm 2, as a cardinality test on
the off-diagonal part of each row, is sufficient for its case split. -/
theorem after_double_domination (D : Agent → Agent → Prop) [DecidableRel D]
    (double : ∀ i, 2 ≤ ((Finset.univ.erase i).filter (D i)).card) : Finish D := by
  apply classify
  intro i j k hij hik hjk
  by_contra hn
  push Not at hn
  have hj : j ∈ (Finset.univ.erase i : Finset Agent) := by simp [hij.symm]
  have hk : k ∈ (Finset.univ.erase i : Finset Agent).erase j := by
    simp [hik.symm, hjk.symm]
  have sub : (Finset.univ.erase i).filter (D i) ⊆ ((Finset.univ.erase i).erase j).erase k := by
    intro x hx
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_erase.mpr
    refine ⟨fun e => hn.2 (e ▸ hd), Finset.mem_erase.mpr ⟨fun e => hn.1 (e ▸ hd), hi⟩⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hk, Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
  have hh := double i
  omega

end AzizMackenzie.FourFinishGraph
