import MainGoLeftAPI

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks Set MeasureTheory ResidueLift Main

abbrev Lower (n q : ℕ) := ∀ m, 0 < m → m < n → Program m q
def LowerCorrect {n q} (child : Lower n q) := ∀ m hm lt (v : Profile m), Verified v (child m hm lt)

noncomputable def lowerTree {n q} (child : Lower n q) (m : ℕ) : Program m q :=
  if h : 0 < m ∧ m < n then child m h.1 h.2 else .done (fun _ => [])

theorem lowerTree_ok {n q} {child : Lower n q} (ok : LowerCorrect child) {m} (pos : 0 < m) (short : m < n)
    (v : Profile m) : Verified v (lowerTree child m) := by rw [lowerTree,dif_pos ⟨pos,short⟩]; exact ok _ _ _ _

def finishHeight (n c B q b : ℕ) := b+2*q+n*(2*B)*c

/-- The final 2B calls per cutter run on the recovered residue. Old GoLeft
payouts are kept outside these calls and need no cached valuation matrix. -/
noncomputable def finalize {n c q b} (core : Core n c) (B : ℕ) (child : Lower n q) (out : AfterGoLeft n)
    (next : Allocation n → Program n b) : Program n (finishHeight n c B q b) :=
  embedBudget (by rw [height_eq,repeated_length]; unfold finishHeight; omega)
    (sweep core (repeated (2*B)) (Frame.seal (start out.remaining)) fun x =>
      dominantBranch out.group x.remaining (join out.paid x.cake) (lowerTree child out.group.card) next)

theorem finalize_ok {n c q b} (hn : 2≤n) (v : Profile n) (core : Core n c) (truth : Honest v core)
    (B : ℕ) (child : Lower n q) (childOK : LowerCorrect child) (out : AfterGoLeft n) {W U}
    (h : AfterGoLeftOK v W U (fraction n B) out) (next : Allocation n → Program n b)
    (post : ∀ a, Division W (holdings a) → EnvyFree v.μ (holdings a) → Verified v (next a)) :
    Verified v (finalize core B child out next) := by
  letI (i : Fin n) := v.finite i
  unfold finalize
  apply embedBudget_ok
  apply sweep_ok v core truth _ _ (start_ok v _ h.rest)
  intro x steps state
  have old := h.apart
  rw [←state.cover,disjoint_union_right] at old
  have cut := steps.all_shrink hn (2*B)
  have small (i : Fin n) : amount i x.remaining ≤ (fraction n B)^2*amount i U := by
    have r := cut i
    change amount i x.remaining ≤ (1-2/(n:ℝ))^(2*B)*amount i out.remaining at r
    rw [Nat.mul_comm 2 B,pow_mul] at r
    exact r.trans (mul_le_mul_of_nonneg_left (h.shrunk i) (sq_nonneg _))
  obtain ⟨div,envy⟩ := join_fair v _ _ h.division state.division old.1 h.fair state.fair
  apply dominantBranch_ok v out.group _ state.rest _ div (disjoint_union_left.mpr ⟨old.2,state.apart⟩)
    envy (fun i _ => (fraction n B)^2*amount i U)
  · intro i no j mem
    rw [holdings_join,combine_value v.μ h.division state.division old.1,
      combine_value v.μ h.division state.division old.1]
    linarith [h.margin i no j mem,state.fair i j]
  · exact decide_eq_true (fun i _ j _ => small i)
  · exact lowerTree_ok childOK h.nonempty h.proper
  · intro a d fair
    have cov := h.cover
    rw [←state.cover,←union_assoc] at cov
    exact post a (cov ▸ d) fair

end AzizMackenzie.MainSchedule