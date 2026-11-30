import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The located half-value subinterval in the divisibility assumption can
start anywhere. We derive continuity of the cumulative valuation from this
assumption, then use the intermediate value theorem to locate every prefix. -/

namespace AzizMackenzie.Divisibility

abbrev Cake := Set.Icc (0 : ℝ) 1

def HasHalfSubinterval (F : ℝ → ℝ) : Prop :=
  ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
    ∃ k l, a ≤ k ∧ k ≤ l ∧ l ≤ b ∧ F l - F k = (F b - F a) / 2

private theorem small_member {s : Set ℝ} (hne : s.Nonempty)
    (nonneg : ∀ d ∈ s, 0 ≤ d) (halve : ∀ d ∈ s, ∃ v ∈ s, v ≤ d / 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ v ∈ s, v < ε := by
  have bounded : BddBelow s := ⟨0, nonneg⟩
  have h : 2 * sInf s ≤ sInf s := by
    apply le_csInf hne
    intro d hd
    obtain ⟨v, hv, hh⟩ := halve d hd
    have := csInf_le bounded hv
    linarith
  apply exists_lt_of_csInf_lt hne
  linarith

/-- Each endpoint has a nontrivial adjacent interval worth at most half the
original mass. The two intervals may overlap. -/
private theorem small_ends {F : ℝ → ℝ} (mono : MonotoneOn F Cake)
    (half : HasHalfSubinterval F) {a b : ℝ} (a0 : 0 ≤ a) (ab : a < b) (b1 : b ≤ 1) :
    (∃ y, a < y ∧ y ≤ b ∧ F y - F a ≤ (F b - F a) / 2) ∧
    (∃ y, a ≤ y ∧ y < b ∧ F b - F y ≤ (F b - F a) / 2) := by
  have ha : a ∈ Cake := ⟨a0, ab.le.trans b1⟩
  have hb : b ∈ Cake := ⟨a0.trans ab.le, b1⟩
  rcases (mono ha hb ab.le).eq_or_lt with he | hp
  · exact ⟨⟨b, ab, le_rfl, by linarith⟩, ⟨a, le_rfl, ab, by linarith⟩⟩
  obtain ⟨k, l, ak, kl, lb, mass⟩ := half a b a0 ab.le b1
  have hk : k ∈ Cake := ⟨a0.trans ak, kl.trans (lb.trans b1)⟩
  have hl : l ∈ Cake := ⟨a0.trans (ak.trans kl), lb.trans b1⟩
  have strict : k < l := by
    apply lt_of_le_of_ne kl
    intro eqp
    rw [eqp] at mass
    linarith
  constructor
  · rcases ak.eq_or_lt with eqp | alt
    · subst k
      exact ⟨l, strict, lb, by linarith⟩
    · have := mono hl hb lb
      exact ⟨k, alt, kl.trans lb, by linarith⟩
  · rcases lb.eq_or_lt with eqp | ltb
    · subst l
      exact ⟨k, ak, strict, by linarith⟩
    · have := mono ha hk ak
      exact ⟨l, ak.trans kl, ltb, by linarith⟩

theorem continuous_of_half {F : ℝ → ℝ} (mono : MonotoneOn F Cake)
    (half : HasHalfSubinterval F) : ContinuousOn F Cake := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have leftBound : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Cake, x - δ < y → F x - F y < ε := by
    by_cases atEdge : x = 0
    · subst x
      exact ⟨1, zero_lt_one, fun y hy _ => by have := mono hx hy hy.1; linarith⟩
    have pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm atEdge)
    let s : Set ℝ := {d | ∃ a : ℝ, 0 ≤ a ∧ a < x ∧ d = F x - F a}
    have ne : s.Nonempty := ⟨_, 0, le_rfl, pos, rfl⟩
    have nn : ∀ d ∈ s, 0 ≤ d := by
      rintro _ ⟨a, ha, hax, rfl⟩
      exact sub_nonneg.mpr (mono ⟨ha, hax.le.trans hx.2⟩ hx hax.le)
    have halve : ∀ d ∈ s, ∃ v ∈ s, v ≤ d / 2 := by
      rintro _ ⟨a, ha, hax, rfl⟩
      obtain ⟨y, hay, hyx, small⟩ := (small_ends mono half ha hax hx.2).2
      exact ⟨_, ⟨y, ha.trans hay, hyx, rfl⟩, small⟩
    obtain ⟨_, ⟨a, ha, hax, rfl⟩, small⟩ := small_member ne nn halve hε
    refine ⟨x - a, sub_pos.mpr hax, ?_⟩
    intro y hy hnear
    have := mono (show a ∈ Cake from ⟨ha, hax.le.trans hx.2⟩) hy (by linarith : a ≤ y)
    linarith
  have rightBound : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Cake, y < x + δ → F y - F x < ε := by
    by_cases atEdge : x = 1
    · subst x
      exact ⟨1, zero_lt_one, fun y hy _ => by have := mono hy hx hy.2; linarith⟩
    have ltOne : x < 1 := lt_of_le_of_ne hx.2 atEdge
    let s : Set ℝ := {d | ∃ b : ℝ, x < b ∧ b ≤ 1 ∧ d = F b - F x}
    have ne : s.Nonempty := ⟨_, 1, ltOne, le_rfl, rfl⟩
    have nn : ∀ d ∈ s, 0 ≤ d := by
      rintro _ ⟨b, hxb, hb, rfl⟩
      exact sub_nonneg.mpr (mono hx ⟨hx.1.trans hxb.le, hb⟩ hxb.le)
    have halve : ∀ d ∈ s, ∃ v ∈ s, v ≤ d / 2 := by
      rintro _ ⟨b, hxb, hb, rfl⟩
      obtain ⟨y, hxy, hyb, small⟩ := (small_ends mono half hx.1 hxb hb).1
      exact ⟨_, ⟨y, hxy, hyb.trans hb, rfl⟩, small⟩
    obtain ⟨_, ⟨b, hxb, hb, rfl⟩, small⟩ := small_member ne nn halve hε
    refine ⟨b - x, sub_pos.mpr hxb, ?_⟩
    intro y hy hnear
    have := mono hy (show b ∈ Cake from ⟨hx.1.trans hxb.le, hb⟩) (by linarith : y ≤ b)
    linarith
  obtain ⟨dl, hdl, boundL⟩ := leftBound
  obtain ⟨dr, hdr, boundR⟩ := rightBound
  refine ⟨min dl dr, lt_min hdl hdr, ?_⟩
  intro y hy near
  rw [Real.dist_eq, abs_lt] at near ⊢
  have := min_le_left dl dr
  have := min_le_right dl dr
  have low := boundL y hy (by linarith)
  have high := boundR y hy (by linarith)
  exact ⟨by linarith, high⟩

/-- Endpoint-zero additivity for adjacent intervals and the half case of the
paper's subinterval-divisibility assumption imply a continuous cumulative
representation. No absolute-continuity or positive-density assumption is used. -/
theorem represents (v : ℝ → ℝ → ℝ)
    (nonneg : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → 0 ≤ v a b)
    (add : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 →
      v a c = v a b + v b c)
    (half : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      ∃ k l, a ≤ k ∧ k ≤ l ∧ l ≤ b ∧ v k l = v a b / 2) :
    MonotoneOn (v 0) Cake ∧ ContinuousOn (v 0) Cake ∧
      ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → v 0 b - v 0 a = v a b := by
  have repr a b (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      v 0 b - v 0 a = v a b := by
    have := add 0 a b le_rfl ha hab hb
    linarith
  have mono : MonotoneOn (v 0) Cake := by
    intro a ha b hb hab
    have := nonneg a b ha.1 hab hb.2
    have := repr a b ha.1 hab hb.2
    linarith
  refine ⟨mono, continuous_of_half mono ?_, repr⟩
  intro a b ha hab hb
  obtain ⟨k, l, ak, kl, lb, h⟩ := half a b ha hab hb
  refine ⟨k, l, ak, kl, lb, ?_⟩
  rw [repr k l (ha.trans ak) kl (lb.trans hb), repr a b ha hab hb]
  exact h

end AzizMackenzie.Divisibility
