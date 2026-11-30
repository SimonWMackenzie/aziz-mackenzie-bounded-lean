import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Exact GoLeft snapshot quotas

Reserve one integer factor for each pair of an original piece label and
an attachment rank. A pair is consumed once. This works for every
adaptive order in which fresh pairs can be consumed.
-/
namespace AzizMackenzie.GoLeft

/-- Rank l ranges from 1 through n−1; the first component is the
original piece label. -/
abbrev Attachment (n : ℕ) := Fin n × Fin (n-1)

def rank {n : ℕ} (a : Attachment n) := a.2.val + 1

def divisor (n l : ℕ) := (n-l+1) * (l*n+1)

theorem rank_bounds {n : ℕ} (a : Attachment n) : 1 ≤ rank a ∧ rank a < n := by
  have h := a.2.isLt
  unfold rank
  omega

theorem divisor_bounds {n l : ℕ} (hl : 1 ≤ l) (hlt : l < n) :
    0 < divisor n l ∧ divisor n l ≤ n^3 := by
  have hleft : n-l+1 ≤ n := by omega
  have hprod : (l+1)*n ≤ n*n := Nat.mul_le_mul_right n hlt
  have hright : l*n+1 ≤ n*n := by
    rw [Nat.add_mul, Nat.one_mul] at hprod
    omega
  constructor
  · unfold divisor
    positivity
  · calc
      _ ≤ n*(n*n) := Nat.mul_le_mul hleft hright
      _ = n^3 := by ring

/-- Size of a working set whose as-yet-unused attachment indices are
exactly free. Initially free contains all n*(n−1) pairs. -/
def stock {n : ℕ} (free : Finset (Attachment n)) :=
  ∏ a ∈ free, divisor n (rank a)

theorem stock_pos {n : ℕ} (free : Finset (Attachment n)) : 0 < stock free := by
  apply Finset.prod_pos
  intro a _
  exact (divisor_bounds (rank_bounds a).1 (rank_bounds a).2).1

theorem stock_step {n : ℕ} {free : Finset (Attachment n)}
    {a : Attachment n} (fresh : a ∈ free) :
    stock free = divisor n (rank a) * stock (free.erase a) :=
  (Finset.mul_prod_erase free (fun b => divisor n (rank b)) fresh).symm

/-- Every quota in both discard phases is an integer, with the two phase
sizes fixed at entry. The first group each discards q leaving q. The
second group each discards n*t leaving t. Both q and t are positive. -/
theorem exact_quotas {n : ℕ} {free : Finset (Attachment n)}
    {a : Attachment n} (fresh : a ∈ free) :
    ∃ q t : ℕ, 0 < q ∧ 0 < t ∧
      stock free = (n-rank a)*q + q ∧
      q = rank a*(n*t) + t ∧
      stock free / (n-rank a+1) = q ∧
      q*n / (rank a*n+1) = n*t ∧
      t = stock (free.erase a) := by
  let l := rank a
  let t := stock (free.erase a)
  let q := (l*n+1)*t
  have ht : 0 < t := stock_pos _
  have hq : 0 < q := Nat.mul_pos (Nat.succ_pos _) ht
  have h : stock free = (n-l+1)*q := by
    rw [stock_step fresh]
    change ((n-l+1)*(l*n+1))*t = (n-l+1)*((l*n+1)*t)
    ring
  refine ⟨q, t, hq, ht, ?_, ?_, ?_, ?_, rfl⟩
  · calc
      stock free = _ := h
      _ = _ := by change (n-l+1)*q=(n-l)*q+q; ring
  · change (l*n+1)*t=l*(n*t)+t
    ring
  · rw [h]
    exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)
  · change ((l*n+1)*t)*n / (l*n+1) = n*t
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.succ_pos _), Nat.mul_comm t n]

/-- The only restriction on an attachment history is that each pair
(piece label, rank) is fresh when consumed. -/
def leftAfter {n : ℕ} (free : Finset (Attachment n)) : List (Attachment n) → Finset (Attachment n)
  | [] => free
  | a :: rest => leftAfter (free.erase a) rest

def runCounts {n : ℕ} (s : ℕ) : List (Attachment n) → ℕ
  | [] => s
  | a :: rest => runCounts ((s / (n-rank a+1)) / (rank a*n+1)) rest

theorem schedule_exact {n : ℕ} (free : Finset (Attachment n)) (ls : List (Attachment n))
    (distinct : ls.Nodup) (available : ∀ a ∈ ls, a ∈ free) :
    runCounts (stock free) ls = stock (leftAfter free ls) := by
  induction ls generalizing free with
  | nil => rfl
  | cons a ls ih =>
    have fresh := available a (by simp)
    have ha := List.nodup_cons.mp distinct
    simp only [runCounts, leftAfter]
    rw [Nat.div_div_eq_div_mul, ← divisor, stock_step fresh,
      Nat.mul_div_cancel_left _ (divisor_bounds (rank_bounds a).1 (rank_bounds a).2).1]
    apply ih _ ha.2
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun e => ha.1 (e ▸ hb), available b (by simp [hb])⟩

/-- The product stock fits within the original C = n^(n^n). -/
theorem original_snapshot_count {n : ℕ} (hn : 5 ≤ n) :
    stock (Finset.univ : Finset (Attachment n)) ≤ n^(n^n) := by
  calc
    stock (Finset.univ : Finset (Attachment n)) ≤
        ∏ _a : Attachment n, n^3 := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro a _
      exact (divisor_bounds (rank_bounds a).1 (rank_bounds a).2).2
    _ = (n^3)^(n*(n-1)) := by simp [Attachment]
    _ = n^(3*(n*(n-1))) := (pow_mul _ _ _).symm
    _ ≤ n^(n^n) := by
      apply Nat.pow_le_pow_right (by omega)
      calc
        3 * (n*(n-1)) ≤ 3 * (n*n) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        _ ≤ n * (n*n) := Nat.mul_le_mul_right _ (by omega)
        _ = n^3 := by ring
        _ ≤ n^n := Nat.pow_le_pow_right (by omega) (by omega)

theorem working_set_nonempty {n : ℕ} (ls : List (Attachment n)) (distinct : ls.Nodup) :
    0 < runCounts (stock (Finset.univ : Finset (Attachment n))) ls := by
  rw [schedule_exact _ _ distinct (fun _ _ => Finset.mem_univ _)]
  exact stock_pos _

end AzizMackenzie.GoLeft
