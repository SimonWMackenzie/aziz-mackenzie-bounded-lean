import MainComplete
import MainCompactBudget
import SelfridgeVerified

namespace AzizMackenzie.MainSchedule
open Target ExtractionMarks MainBounds

theorem compact_full {n} (h : 5≤n) :
    fullHeight n (compact (n-1)) (0+2*(n*(n-1))*compact (n-1)) ≤ compact n := by
  let N := snapshots n
  let B := batches n
  let M := bonusCount n
  let Q := (n^2)^(n+1)
  let rq := compact (n-1)
  have eq : fullHeight n rq (0+2*(n*(n-1))*rq) =
      n+N*Q+(M+1)*iterationCost n N Q B+n*(2*B)*Q+(2*n*(n-1)+4)*rq := by
    simp only [fullHeight,prepare_height,height_eq,branchHeight,finishHeight]
    dsimp only [B,M,N,Q]; ring
  rw [show fullHeight n (compact (n-1)) _ = _ from eq,compact,if_neg (by omega : n≠1),if_neg (by omega : ¬n≤4)]
  exact (level_charge h).trans (le_max_right _ _)

structure CompactGoLeft where
  run : ∀ n, 5≤n → (child : Lower n (compact (n-1))) →
    SuccessHandler n (snapshots n) (0+2*(n*(n-1))*compact (n-1))
  ok : ∀ n (h : 5≤n) child, LowerCorrect child →
    (run n h child).Correct (batches n) (by omega)

/-- The GoLeft node, including all its recursively simulated physical queries,
fits the published bound for the largest proper child. -/
noncomputable def CompactGoLeft.atGob (g : CompactGoLeft) {n b} (h : 5≤n)
    (child : Lower n (compact (n-1))) (base : Bases (snapshots n) n) (x : Frame n)
    (fs : List (AssignedStrips n)) (tail : Table n) (next : AfterGoLeft n → Program n b) :
    Program n (b+queryBound (n-1)) :=
  embedBudget (Nat.add_le_add_left (by simpa only [Nat.zero_add,Nat.mul_assoc] using gob_compact h) b)
    ((g.run n h child).run base x fs tail next)

structure CompactSmall where
  run : ∀ n, 0<n → n≤4 → Program n (compact n)
  ok : ∀ n pos small (p : Profile n), Verified p (run n pos small)

private theorem smallCap {n} (h : n≠1) : 584≤compact n := by rw [compact,if_neg h]; split <;> omega

noncomputable def smallCompactTree {q} (four : Program 4 q) (cap : q≤584) :
    ∀ n, 0<n → n≤4 → Program n (compact n)
  | 0,h,_ => False.elim (by omega)
  | 1,_,_ => embedBudget (Nat.zero_le _) singleton
  | 2,_,_ => embedBudget ((by decide : 4≤584).trans (smallCap (by decide))) cutChoose
  | 3,_,_ => embedBudget ((by decide : 18≤584).trans (smallCap (by decide))) Selfridge.threeAgent
  | 4,_,_ => embedBudget (cap.trans (smallCap (by decide))) four
  | _+5,_,small => False.elim (by omega)

noncomputable def compactBases {q} (four : Program 4 q) (cap : q≤584) (ok : ∀ p, Verified p four) : CompactSmall where
  run := smallCompactTree four cap
  ok n h small p := by
    obtain rfl|rfl|rfl|rfl : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    · rw [smallCompactTree]; exact embedBudget_ok (Nat.zero_le (compact 1)) (singleton_ok p)
    · rw [smallCompactTree]; exact embedBudget_ok ((by decide : 4≤584).trans (smallCap (n:=2) (by decide))) (cutChoose_ok p)
    · rw [smallCompactTree]; exact embedBudget_ok ((by decide : 18≤584).trans (smallCap (n:=3) (by decide))) (Selfridge.threeAgent_ok p)
    · rw [smallCompactTree]; exact embedBudget_ok (cap.trans (smallCap (n:=4) (by decide))) (ok p)

/-- The actual tree passed into GoLeft at a smaller population has the
stronger compact index. This index is retained all the way through recursion. -/
noncomputable def compactTree (base : CompactSmall) (handler : CompactGoLeft) (n : ℕ) (pos : 0<n) :
    Program n (compact n) := by
  by_cases small : n≤4
  · exact base.run n pos small
  · have h : 5≤n := by omega
    let child : Lower n (compact (n-1)) := fun m pm fewer =>
      embedBudget (compact_mono pm (show m≤n-1 by omega)) (compactTree base handler m pm)
    exact embedBudget (compact_full h) (large h child (handler.run n h child))
termination_by n

theorem compactTree_ok (base : CompactSmall) (handler : CompactGoLeft) (n : ℕ) (pos : 0<n) :
    ∀ p : Profile n, Verified p (compactTree base handler n pos) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    rw [compactTree]
    split
    next small => exact base.ok n pos small p
    next big =>
      apply embedBudget_ok _
      apply large_ok
      · intro m pm fewer v; exact embedBudget_ok _ (ih m fewer pm v)
      · apply handler.ok
        intro m pm fewer v; exact embedBudget_ok _ (ih m fewer pm v)

noncomputable def asPublished (base : CompactSmall) (handler : CompactGoLeft) (n : ℕ) (pos : 0<n) :
    Program n (bound n) := embedBudget (compact_printed pos) (compactTree base handler n pos)

theorem publishedTarget (base : CompactSmall) (handler : CompactGoLeft) : MainTarget (asPublished base handler) :=
  fun n pos p => embedBudget_ok _ (compactTree_ok base handler n pos p)

end AzizMackenzie.MainSchedule