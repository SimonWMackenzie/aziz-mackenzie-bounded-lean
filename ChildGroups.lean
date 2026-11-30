import ChildExits
import Mathlib.Data.Finset.Sort

/-! Enumerate each recursive subgroup in original agent order. Its physical
labels therefore agree with the requested group, and both proper subgroups
have positive, smaller populations for the recursive call. -/
namespace AzizMackenzie.ResidueLift
open Set

def groupEmbedding {n : ℕ} (s : Finset (Fin n)) : Fin s.card ↪ Fin n :=
  (s.orderEmbOfFin rfl).toEmbedding

@[simp] theorem groupEmbedding_range {n : ℕ} (s : Finset (Fin n)) :
    range (groupEmbedding s) = (s : Set (Fin n)) := s.range_orderEmbOfFin rfl

theorem complementary_groups {n : ℕ} (s : Finset (Fin n)) :
    range (groupEmbedding sᶜ) = (range (groupEmbedding s))ᶜ := by
  simp only [groupEmbedding_range,Finset.coe_compl]

theorem recursive_populations {n : ℕ} (s : Finset (Fin n)) (present : s.Nonempty)
    (proper : s.card < n) :
    0 < s.card ∧ s.card < n ∧ 0 < (sᶜ).card ∧ (sᶜ).card < n := by
  have positive := Finset.card_pos.mpr present
  have count : (sᶜ).card = n-s.card := by simp [Finset.card_compl]
  omega

end AzizMackenzie.ResidueLift

