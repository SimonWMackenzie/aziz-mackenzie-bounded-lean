import FourProbe
import ResidueGrid

/-! Reuse the cutter's known prefix value and record only the other
three observers when a persistent grid cell is split. -/
namespace AzizMackenzie.FourCheapGrid
open Target FourProbe
abbrev A := Fin 4
abbrev Table := FourMarks.Table

noncomputable def split {k} (i : A) (xs : Table) (t : ℝ) (next : Result → Program 4 k) : Program 4 (k+4) :=
  run i xs t (fun q => record q next)

theorem split_ok {k} (P : Profile 4) (i : A) (xs : Table) (t : ℝ)
    (v : Physical.TableValid (PhysicalTarget.profileVal P) xs) (nonneg : 0 ≤ t) (fit : t ≤ Physical.amount i xs)
    (next : Result → Program 4 k)
    (post : ∀ r, Physical.Certified (PhysicalTarget.profileVal P) i xs t r → Verified P (next r)) :
    Verified P (split i xs t next) := by
  exact run_ok P i xs t v nonneg fit _ (fun q h => record_ok P q i xs t h _ (post _ h.physical))

def depth (k : ℕ) : ℕ → ℕ | 0 => k | n+1 => depth k n + 4
noncomputable def draw {k} (i : A) (t : ℝ) : (n : ℕ) → Table → (List Table → Program 4 k) → Program 4 (depth k n)
  | 0, xs, next => next [xs]
  | n+1, xs, next => split i xs t (fun r => draw i t n r.right (fun ls => next (r.left::ls)))

theorem correct {k} (P : Profile 4) (i : A) (t : ℝ) (n : ℕ) (xs : Table)
    (v : Physical.TableValid (PhysicalTarget.profileVal P) xs) (ht : 0 ≤ t)
    (eq : Physical.amount i xs = ((n:ℝ)+1)*t) (next : List Table → Program 4 k)
    (post : ∀ ls, ls.length=n+1 →
      ResidueGrid.Chain (PhysicalTarget.profileVal P) i t xs ls → Verified P (next ls)) :
    Verified P (draw i t n xs next) := by
  induction n generalizing xs next with
  | zero => exact post [xs] rfl (.last _ v (by simpa using eq))
  | succ n ih =>
    have mass : Physical.amount i xs = ((n:ℝ)+2)*t := by rw [eq]; push_cast; ring
    have fit : t ≤ Physical.amount i xs := by rw [mass]; nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) ht]
    apply split_ok P i xs t v ht fit
    intro r h
    have rest := h.conserve i
    rw [h.target,mass] at rest
    apply ih r.right h.rightValid (by linarith)
    intro ls len chain
    exact post _ (by simp [len]) (.more h chain)

noncomputable def equalParts {k} (i : A) (n : ℕ) (xs : Table) (next : List Table → Program 4 k) :=
  draw i (Physical.amount i xs / ((n:ℝ)+1)) n xs next

theorem equalParts_ok {k} (P : Profile 4) (i : A) (n : ℕ) (xs : Table)
    (v : Physical.TableValid (PhysicalTarget.profileVal P) xs) (next : List Table → Program 4 k)
    (post : ∀ ls, ls.length=n+1 → ResidueGrid.Chain (PhysicalTarget.profileVal P) i
      (Physical.amount i xs/((n:ℝ)+1)) xs ls → Verified P (next ls)) :
    Verified P (equalParts i n xs next) := by
  have nn (zs : Table) (v : Physical.TableValid (PhysicalTarget.profileVal P) zs) : 0 ≤ Physical.amount i zs := by
    induction zs with
    | nil => exact le_rfl
    | cons c cs ih =>
      have hc := v c (by simp)
      change 0 ≤ c.cached i + Physical.amount i cs
      rw [hc.values]
      exact add_nonneg ((PhysicalTarget.profileVal P i).nonneg hc.left hc.right hc.order)
        (ih (fun d hd => v d (List.mem_cons_of_mem _ hd)))
  apply correct P i _ _ _ v (div_nonneg (nn xs v) (by positivity)) _ _ post
  field_simp
end AzizMackenzie.FourCheapGrid

