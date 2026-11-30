import Physical
import Divisibility

/-! Bridge from the paper's interval axioms to the continuous cumulative
valuation used by the physical Robertson–Webb split. -/

namespace AzizMackenzie.RawValuation

open AzizMackenzie.Physical

/-- Adjacent additivity interprets interval endpoints with the paper's
zero-value endpoint convention. Divisibility has no prefix requirement. -/
structure Input where
  value : ℝ → ℝ → ℝ
  nonnegative : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ value a b
  adjacent : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 →
    value a b + value b c = value a c
  divisible : ∀ a b k : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ k → k ≤ 1 →
    ∃ p q, a ≤ p ∧ p ≤ q ∧ q ≤ b ∧ value p q = k * value a b

theorem Input.represents (I : Input) :
    MonotoneOn (I.value 0) UnitCake ∧ ContinuousOn (I.value 0) UnitCake ∧
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → I.value 0 b - I.value 0 a = I.value a b := by
  apply Divisibility.represents I.value I.nonnegative
  · intro a b c ha hab hbc hc
    exact (I.adjacent a b c ha hab hbc hc).symm
  · intro a b ha hab hb
    obtain ⟨p,q,hap,hpq,hqb,half⟩ :=
      I.divisible a b (1/2) ha hab hb (by norm_num) (by norm_num)
    exact ⟨p,q,hap,hpq,hqb,by linarith⟩

def Input.valuation (I : Input) : Valuation :=
  ⟨I.value 0, I.represents.1, I.represents.2.1⟩

theorem Input.interval_eq (I : Input) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    I.valuation.mass a b = I.value a b := I.represents.2.2 a b ha hab hb

end AzizMackenzie.RawValuation
