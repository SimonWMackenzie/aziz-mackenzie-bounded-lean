import ExtractionTables
import ResidueGrid
import Connected
namespace AzizMackenzie.ConnectedCuts
open Physical PhysicalTarget Target SuffixCut IntervalLists ExtractionMarks Set
variable {n : ℕ}

theorem pieceCounts {xs ls rs : List Interval} (p : Partition xs ls rs) :
    ls.length ≤ xs.length ∧ rs.length ≤ xs.length := by
  induction p with
  | start => simp
  | pass c part ih => simp only [List.length_cons]; omega
  | inside => simp

/-- Full pieces cut from one gap, followed by the unused tail. Each recorded
split acts on the remainder of the very same connected interval. -/
inductive Sliced (p : Profile n) (i : Fin n) (t : ℝ) :
    Table n → List (Table n) → Table n → Prop where
  | stop (xs : Table n) (valid : TableValid (profileVal p) xs) : Sliced p i t xs [] xs
  | cut {xs r out tail} (parts : Certified (profileVal p) i xs t r)
      (remaining : Sliced p i t r.right out tail) : Sliced p i t xs (r.left :: out) tail

noncomputable def draw {b : ℕ} (i : Fin n) (t : ℝ) :
    (k : ℕ) → Table n → (List (Table n) → Table n → Program n b) → Program n (ResidueGrid.height n b k)
  | 0,xs,next => next [] xs
  | k+1,xs,next => CompileTrim.split i xs t fun r => draw i t k r.right fun out tail => next (r.left::out) tail

theorem draw_ok {b : ℕ} (p : Profile n) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) (k : ℕ)
    (xs : Table n) (valid : TableValid (profileVal p) xs) (fits : (k:ℝ)*t ≤ amount i xs)
    (next : List (Table n) → Table n → Program n b)
    (after : ∀ out tail, out.length = k → Sliced p i t xs out tail → Verified p (next out tail)) :
    Verified p (draw i t k xs next) := by
  induction k generalizing xs next with
  | zero => exact after [] xs rfl (.stop _ valid)
  | succ k ih =>
    have one : t ≤ amount i xs := by
      push_cast at fits
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k) ht]
    apply CompileTrim.split_ok p i xs t valid ht one
    intro r correct
    have enough : (k:ℝ)*t ≤ amount i r.right := by
      have sum := correct.conserve i
      rw [correct.target] at sum
      push_cast at fits
      linarith
    apply ih r.right correct.rightValid enough
    intro out tail count parts
    exact after _ _ (by simp [count]) (.cut correct parts)

theorem geometry {p : Profile n} {i : Fin n} {t : ℝ} {xs out tail}
    (steps : Sliced p i t xs out tail) (one : xs.length ≤ 1) :
    (∀ y ∈ out, TableValid (profileVal p) y ∧ y.length ≤ 1 ∧ amount i y = t) ∧
    TableValid (profileVal p) tail ∧ tail.length ≤ 1 ∧
    (out.length:ℝ)*t + amount i tail = amount i xs := by
  induction steps with
  | stop xs valid => simp [valid,one]
  | @cut xs r out tail part rest ih =>
    obtain ⟨left,right⟩ := pieceCounts part.partition
    simp only [List.length_map] at left right
    obtain ⟨all,valid,oneTail,mass⟩ := ih (right.trans one)
    refine ⟨?_,valid,oneTail,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|later
      · exact ⟨part.leftValid,left.trans one,part.target⟩
      · exact all _ later
    · have conservation := part.conserve i
      rw [part.target] at conservation
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith

noncomputable def count (i : Fin n) (t : ℝ) (xs : Table n) : ℕ := ⌊amount i xs / t⌋₊

theorem count_fits (i : Fin n) {t : ℝ} (pos : 0 < t) (xs : Table n) (mass : 0 ≤ amount i xs) :
    (count i t xs : ℝ)*t ≤ amount i xs ∧ amount i xs < ((count i t xs : ℝ)+1)*t := by
  exact ⟨(le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg mass pos.le)),
    (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)⟩

end AzizMackenzie.ConnectedCuts

