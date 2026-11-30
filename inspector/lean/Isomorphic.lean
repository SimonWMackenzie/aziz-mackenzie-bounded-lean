import GoLeft
import MainBounds
import Mathlib.Combinatorics.Pigeonhole

/-! Selecting actual snapshots of a common extraction type, as in Claim 3.
The selection only reads the order of named extractors for each original holder. -/
namespace AzizMackenzie.Isomorphic

abbrev Orders (n : ℕ) := Fin n → List (Fin n)
abbrev Signature (n : ℕ) := Fin n → Fin (n-1) → Option (Fin n)

def encode {n : ℕ} (r : Orders n) : Signature n :=
  fun owner slot => (r owner)[slot.val]?

theorem decode_eq {n : ℕ} {r s : Orders n}
    (hr : ∀ a, (r a).length ≤ n-1) (hs : ∀ a, (s a).length ≤ n-1)
    (he : encode r = encode s) : r = s := by
  funext a
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n-1
  · exact congrFun (congrFun he a) ⟨j,hj⟩
  · have ra := hr a
    have sa := hs a
    rw [List.getElem?_eq_none (by omega : (r a).length ≤ j),
        List.getElem?_eq_none (by omega : (s a).length ≤ j)]

private theorem signature_budget (n : ℕ) (hn : 5 ≤ n) :
    Fintype.card (Signature n) * n^(n^n) ≤ MainBounds.snapshots n := by
  have positive : 0 < n := by omega
  have n2 : n+1 ≤ n^2 := by nlinarith [show 0 ≤ (n-2)*(n-2) by omega, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have cubic : n^3 ≤ n^n := Nat.pow_le_pow_right positive (by omega)
  have sn : n+1 ≤ n^n := n2.trans (Nat.pow_le_pow_right positive (by omega))
  have sig : Fintype.card (Signature n) ≤ n^(n^n) := by
    calc
      Fintype.card (Signature n) = ((n+1)^(n-1))^n := by simp [Signature]
      _ ≤ ((n^2)^(n-1))^n := Nat.pow_le_pow_left (Nat.pow_le_pow_left n2 _) _
      _ = n^((2*(n-1))*n) := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
      _ ≤ n^(n^n) := by
        apply Nat.pow_le_pow_right positive
        apply le_trans _ cubic
        calc
          (2*(n-1))*n ≤ (n*n)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.sub_le _ _))
          _ = n^3 := by ring
  calc
    _ ≤ n^(n^n) * n^(n^n) := Nat.mul_le_mul_right _ sig
    _ = n^(n^n + n^n) := (pow_add _ _ _).symm
    _ ≤ n^(n^(n^n)) := by
      apply Nat.pow_le_pow_right positive
      calc
        n^n + n^n = n^n * 2 := by ring
        _ ≤ n^n * n := Nat.mul_le_mul_left _ (by omega)
        _ = n^(n+1) := (pow_succ _ _).symm
        _ ≤ n^(n^n) := Nat.pow_le_pow_right positive sn

/-- Any bounded-length extraction orders give exactly C isomorphic snapshots. -/
theorem claim_three (n : ℕ) (hn : 5 ≤ n)
    (orders : Fin (MainBounds.snapshots n) → Orders n)
    (bounded : ∀ j k, (orders j k).length ≤ n-1) :
    ∃ pool : Finset (Fin (MainBounds.snapshots n)), pool.card = n^(n^n) ∧
      ∀ j ∈ pool, ∀ h ∈ pool, orders j = orders h := by
  classical
  let f := fun j => encode (orders j)
  have fits : Fintype.card (Signature n) * n^(n^n) ≤ Fintype.card (Fin (MainBounds.snapshots n)) := by
    simpa using signature_budget n hn
  obtain ⟨y, enough⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f fits
  obtain ⟨pool, sub, card⟩ := Finset.exists_subset_card_eq enough
  refine ⟨pool, card, ?_⟩
  intro j hj h hh
  exact decode_eq (bounded j) (bounded h)
    (((Finset.mem_filter.mp (sub hj)).2).trans (Finset.mem_filter.mp (sub hh)).2.symm)

end AzizMackenzie.Isomorphic
