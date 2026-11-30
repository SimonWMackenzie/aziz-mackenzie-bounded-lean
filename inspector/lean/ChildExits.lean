import ChildHoldings
import ResidueProgram

/-! The actual parent continuation for each Main exit. The child programs work
with their own local labels and see only the corresponding restricted profile.
The parent receives explicit finite lists of physical cells for every agent. -/
namespace AzizMackenzie.ResidueLift
open Set MeasureTheory Target Main

noncomputable def dominanceCall {n m k b : ℕ} (who : Fin m ↪ Fin n) (rs : List (Row n))
    (old : Allocation n) (p : Program m k) (next : Allocation n → Program n b) :
    Program n (k*2+b) :=
  runOn who rs (fun child => next (join old (embed who child))) p

theorem dominanceCall_ok {n m k b} (v : Profile n) (who : Fin m ↪ Fin n) (rs : List (Row n))
    (sound : Sound v rs) (old : Allocation n) {C : Set ℝ}
    (hp : Division C (holdings old)) (sep : Disjoint C (region rs))
    (ef : EnvyFree v.μ (holdings old))
    (dom : ∀ i, i ∉ range who → ∀ j ∈ range who, (v.μ i).real (holdings old j) +
      (v.μ i).real (region rs) ≤ (v.μ i).real (holdings old i))
    (p : Program m k) (ok : Verified (restricted v who (region rs)) p)
    (next : Allocation n → Program n b) (post : ∀ out, Division (C ∪ region rs) (holdings out) →
      EnvyFree v.μ (holdings out) → Verified v (next out)) :
    Verified v (dominanceCall who rs old p next) := by
  apply runOn_ok v who rs sound _ _ p ok
  intro child hc ec
  obtain ⟨div,fair⟩ := join_dominance v who old child hp hc sep ef ec dom
  exact post _ div fair

noncomputable def discrepancyCalls {n m l k t b : ℕ} (highGroup : Fin m ↪ Fin n)
    (lowGroup : Fin l ↪ Fin n) (left right : List (Row n)) (p : Program m k) (q : Program l t)
    (next : Allocation n → Program n b) : Program n (k*2 + (t*2+b)) :=
  runOn highGroup left (fun lhs => runOn lowGroup right (fun rhs =>
    next (join (embed highGroup lhs) (embed lowGroup rhs))) q) p

theorem discrepancyCalls_ok {n m l k t b : ℕ} (v : Profile n) (highGroup : Fin m ↪ Fin n)
    (lowGroup : Fin l ↪ Fin n) (groups : range lowGroup = (range highGroup)ᶜ)
    (left right : List (Row n)) (sl : Sound v left) (sr : Sound v right)
    (sep : Disjoint (region left) (region right))
    (high : ∀ i ∈ range highGroup, (n : ℝ)*(v.μ i).real (region right) ≤ (v.μ i).real (region left))
    (low : ∀ i, i ∉ range highGroup → (n : ℝ)*(v.μ i).real (region left) ≤ (v.μ i).real (region right))
    (p : Program m k) (okp : Verified (restricted v highGroup (region left)) p)
    (q : Program l t) (okq : Verified (restricted v lowGroup (region right)) q)
    (next : Allocation n → Program n b) (post : ∀ out, Division (region left ∪ region right) (holdings out) →
      EnvyFree v.μ (holdings out) → Verified v (next out)) :
    Verified v (discrepancyCalls highGroup lowGroup left right p q next) := by
  apply runOn_ok v highGroup left sl _ _ p okp
  intro lhs dl el
  apply runOn_ok v lowGroup right sr _ _ q okq
  intro rhs dr er
  obtain ⟨div,fair⟩ := join_discrepancy v highGroup lowGroup groups lhs rhs dl dr sep el er high low
  exact post _ div fair

end AzizMackenzie.ResidueLift

