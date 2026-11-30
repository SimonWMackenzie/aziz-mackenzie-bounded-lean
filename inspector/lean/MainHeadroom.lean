import MainBounds
namespace AzizMackenzie.MainBounds

def heightTower : ℕ → ℕ → ℕ
  | 0,_ => 1
  | d+1,n => n^(heightTower d n)

theorem tower_pos (d : ℕ) {n : ℕ} (hn : 0<n) : 0 < heightTower d n := by
  cases d with
  | zero => exact Nat.zero_lt_one
  | succ d => exact Nat.pow_pos hn

theorem tower_mono {a b : ℕ} (positive : 0<a) (le : a≤b) (d : ℕ) :
    heightTower d a ≤ heightTower d b := by
  induction d with
  | zero => rfl
  | succ d ih => exact (Nat.pow_le_pow_right positive ih).trans (Nat.pow_le_pow_left le _)

theorem tower_strict {a b : ℕ} (pos : 0<a) (lt : a<b) (d : ℕ) :
    heightTower (d+1) a < heightTower (d+1) b :=
  (Nat.pow_le_pow_right pos (tower_mono pos lt.le d)).trans_lt
    (Nat.pow_lt_pow_left lt (Nat.ne_of_gt (tower_pos d (pos.trans lt))))

theorem query_mono {a b : ℕ} (positive : 0<a) (le : a≤b) : queryBound a ≤ queryBound b := by
  simpa [heightTower,queryBound,batches,snapshots] using tower_mono positive le 6

private theorem linear_room {x : ℕ} (hx : 4 ≤ x) : 26*x+2 ≤ 5^x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4+(k+1) = (4+k)+1 by omega,pow_succ]
    omega

theorem predecessor_room {n : ℕ} (big : 5≤n) :
    batches (n-1) + (12*snapshots n+1) ≤ batches n := by
  have pos : 0 < n-1 := by omega
  have old : snapshots (n-1) < snapshots n := by
    simpa [heightTower,snapshots] using tower_strict pos (show n-1<n by omega) 3
  have npos : 0<n := by omega
  have twice : 2 * batches (n-1) ≤ batches n := by
    calc
      2*batches (n-1) ≤ n*(n^(snapshots (n-1))) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
      _ = n^(snapshots (n-1)+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ batches n := Nat.pow_le_pow_right npos old
  have minSize : 4 ≤ snapshots n := by
    have small := tower_mono (a:=2) (b:=n) (by decide) (by omega) 4
    have lo : 4 ≤ heightTower 4 2 := by decide
    simpa [heightTower,snapshots] using lo.trans small
  have allowance := (linear_room minSize).trans (Nat.pow_le_pow_left big (snapshots n))
  change 26*snapshots n+2 ≤ batches n at allowance
  omega

/-- A node may reserve the entire bound for the largest proper child at every
smaller call. This permits a single budget independent of observed answers. -/
theorem node_and_children {n localQ copies : ℕ} (big : 5≤n)
    (localBound : localQ ≤ (batches n)^12) (branches : copies ≤ (batches n)^12) :
    localQ + copies*queryBound (n-1) ≤ queryBound n := by
  have pn : 0<n := by omega
  have unit : 1 ≤ (n : ℕ)^batches (n-1) := Nat.one_le_pow _ _ pn
  have q : queryBound (n-1) ≤ n^(batches (n-1)) := Nat.pow_le_pow_left (Nat.sub_le n 1) _
  calc
    localQ + copies*queryBound (n-1) ≤ 2*((batches n)^12 * n^batches (n-1)) := by
      have a := localBound.trans (Nat.le_mul_of_pos_right ((batches n)^12) unit)
      have b := Nat.mul_le_mul branches q
      omega
    _ ≤ n*((batches n)^12 * n^batches (n-1)) := Nat.mul_le_mul_right _ (by omega)
    _ = n^(batches (n-1)+(12*snapshots n+1)) := by
      unfold batches
      rw [←pow_mul]
      simp only [pow_add,pow_one,Nat.mul_comm 12 (snapshots n)]
      ring
    _ ≤ queryBound n := Nat.pow_le_pow_right pn (predecessor_room big)
end AzizMackenzie.MainBounds


