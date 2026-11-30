import ConnectedGaps
import ExtractionAttempt
namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks Set
variable {n b : ℕ}

/-- Read each gap from its two actual endpoints. The number of evaluations
is the number of gaps times the number of agents. -/
def readCost (n b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => readCost n b k+n

theorem readCost_eq (n b k : ℕ) : readCost n b k = b+k*n := by
  induction k with
  | zero => simp [readCost]
  | succ k ih => rw [readCost,ih]; ring

def gather (gaps : List (Point × Point)) (next : List (Physical.Cell n) → Program n b) :
    Program n (readCost n b gaps.length) :=
  match gaps with
  | [] => next []
  | g::gs => CompileTrim.readCell g.1 g.2 fun c => gather gs fun cs => next (c::cs)

theorem gather_ok (p : Profile n) (gaps : List (Point × Point)) (legal : ∀ g ∈ gaps, g.1 ≤ g.2)
    (next : List (Physical.Cell n) → Program n b)
    (post : ∀ xs, xs.map Physical.Cell.ends = gaps.map (fun g => (g.1.val,g.2.val)) →
      TableValid (profileVal p) xs → Verified p (next xs)) : Verified p (gather gaps next) := by
  induction gaps generalizing next with
  | nil => exact post [] rfl (by simp [TableValid])
  | cons g gs ih =>
    apply CompileTrim.readCell_ok p _ _ (legal _ List.mem_cons_self)
    intro c ends ok
    apply ih (fun a ha => legal a (List.mem_cons_of_mem _ ha))
    intro cs coords good
    apply post (c::cs) (by simp [ends,coords])
    intro e he
    exact (List.mem_cons.mp he).elim (fun eq => eq ▸ ok) (good e)

structure Batch (n : ℕ) where
  pieces : List (Table n)
  tail : Table n

noncomputable def sliceCost (i : Fin n) (t : ℝ) (b : ℕ) : List (Physical.Cell n) → ℕ
  | [] => b
  | c::xs => ResidueGrid.height n (sliceCost i t b xs) (count i t [c])

theorem sliceCost_eq (i : Fin n) (t : ℝ) (b : ℕ) (xs : List (Physical.Cell n)) :
    sliceCost i t b xs = b + (xs.map (fun c => count i t [c])).sum*(n+1) := by
  induction xs with
  | nil => simp [sliceCost]
  | cons c xs ih => simp only [sliceCost,ResidueGrid.height_eq,ih,List.map_cons,List.sum_cons]; ring

noncomputable def sliceAll (i : Fin n) (t : ℝ) (xs : List (Physical.Cell n))
    (next : List (Batch n) → Program n b) : Program n (sliceCost i t b xs) :=
  match xs with
  | [] => next []
  | c::cs => draw i t (count i t [c]) [c] fun pieces tail =>
      sliceAll i t cs fun rest => next (⟨pieces,tail⟩::rest)

theorem sliceAll_ok (p : Profile n) (i : Fin n) (t : ℝ) (pos : 0<t)
    (xs : List (Physical.Cell n)) (valid : TableValid (profileVal p) xs)
    (next : List (Batch n) → Program n b)
    (post : ∀ outs, List.Forall₂ (fun (c : Physical.Cell n) (a : Batch n) =>
      a.pieces.length = count i t [c] ∧ Sliced p i t [c] a.pieces a.tail) xs outs →
      Verified p (next outs)) : Verified p (sliceAll i t xs next) := by
  induction xs generalizing next with
  | nil => exact post [] .nil
  | cons c cs ih =>
    have vc := valid c List.mem_cons_self
    have cash : 0 ≤ amount i [c] := by
      simp only [amount,add_zero,vc.values i]
      exact (profileVal p i).nonneg vc.left vc.right vc.order
    apply draw_ok p i t pos.le _ _ (by simpa [TableValid] using vc) (count_fits i pos [c] cash).1
    intro pieces tail size cut
    apply ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    intro out checked
    exact post _ (.cons ⟨size,cut⟩ checked)

end AzizMackenzie.ConnectedCuts


