import GoLeftTransaction
import ReserveExit
namespace AzizMackenzie.GoLeftPhysical
open GoLeftReserve Set MeasureTheory GoLeftControl
variable {J : Type*} [DecidableEq J] {n : ℕ}
variable {s : Snapshots J (Fin n) ℝ} {μ : Fin n → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
variable (h : s.Measured μ) (x : Holdings J (Fin n) ℝ) (labels : Equiv.Perm (Fin n))
    (available : ∀ i, s.rank (labels i) i ≤ x.depth (labels i))
    (bounds : ∀ k, x.depth k ≤ (s.extractors k).length)

noncomputable def nowGap (i a : Fin n) (j : J) := (μ i).real (award s labels i j) - (μ i).real (award s labels a j)

noncomputable def finalRow (i a : Fin n) (j : J) : FrozenRow (Fin n) := {
  families := Finset.univ
  occupied := labels a
  membership := Finset.mem_univ _
  stripValue := (s.table h i a).strips j
  mono := (s.table h i a).mono j
  bonus := (s.table h i a).bonus j
  level := x.depth
  targetRank := fun k => s.rank k a
  cutoff := s.rank (labels a) a
  allowed := le_min (available a) le_rfl
  actualGap := nowGap (s:=s) (μ:=μ) labels i a j
  valuation := (s.frozen_gain h i a j labels ((available i).trans (bounds _))).symm.le }

def finalBank (i : Fin n) := x.bank i ∪ pool x.live (award s labels i)

include available bounds in
theorem closeGap (apart : SeparatedRows s) (old : BankOutside s x) (i a : Fin n) :
    (μ i).real (finalBank (s:=s) x labels i) - (μ i).real (finalBank (s:=s) x labels a) =
    (x.account (μ i) i a).frozenGap + x.live.sum (nowGap (s:=s) (μ:=μ) labels i a) := by
  have inside (j : J) (c : Fin n) : award s labels c j ⊆ rowLand s j :=
    (released_within s j _ ((available c).trans (bounds _))).trans (land_in_row s j _)
  have meas (j : J) (c : Fin n) : MeasurableSet (award s labels c j) :=
    (s.base_meas j _).union (prefix_measurable (s.strip_meas j _) _)
  have eq (c : Fin n) : (μ i).real (finalBank (s:=s) x labels c) =
      (μ i).real (x.bank c) + x.live.sum (fun j => (μ i).real (award s labels c j)) := by
    have db : Disjoint (x.bank c) (pool x.live (award s labels c)) := by
      apply disjoint_left.mpr
      intro z bz qz
      obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp qz
      exact (old c j hj).notMem_of_mem_left bz (inside j c hz)
    have mp : MeasurableSet (pool x.live (award s labels c)) :=
      Finset.measurableSet_biUnion _ (fun j _ => meas j c)
    rw [finalBank,measureReal_union db mp,pool_value]
    · exact fun _ _ _ _ ne => (row_separation s apart _ _ ne).mono (inside _ c) (inside _ c)
    · exact fun j _ => meas j c
  rw [eq,eq]
  simp only [Holdings.account,nowGap,Finset.sum_sub_distrib]
  ring

include available bounds in
theorem final_envy (apart : SeparatedRows s) (out : BankOutside s x) (i a : Fin n)
    (solvent : ((s.table h i a).account (x.account (μ i) i a)).reserve ≤ (x.account (μ i) i a).frozenGap) :
    (μ i).real (finalBank (s:=s) x labels a) ≤ (μ i).real (finalBank (s:=s) x labels i) := by
  apply sub_nonneg.mp
  rw [closeGap x labels available bounds apart out]
  apply final_gap x.live _ _ ((s.table h i a).account (x.account (μ i) i a)) solvent rfl
  exact fun j _ => (finalRow h x labels available bounds i a j).nonneg

include available bounds in
theorem final_margin (apart : SeparatedRows s) (out : BankOutside s x) (i a k : Fin n)
    (solvent : ((s.table h i a).account (x.account (μ i) i a)).reserve ≤ (x.account (μ i) i a).frozenGap)
    (live : x.live.Nonempty) (previous : s.rank k a < x.depth k ∨ s.rank k a = x.depth k ∧ labels a = k)
    {gross ceiling : ℝ} (big : ∀ j ∈ x.live, gross ≤ (s.table h i a).bonus j k)
    (cost : ∀ j ∈ x.live, (s.table h i a).strips j k (x.depth k) ≤ ceiling) :
    gross-ceiling ≤ (μ i).real (finalBank (s:=s) x labels i) - (μ i).real (finalBank (s:=s) x labels a) := by
  obtain ⟨j,hj⟩ := live
  rw [closeGap x labels available bounds apart out]
  exact exit_margin x.live (finalRow h x labels available bounds i a)
    ((s.table h i a).account (x.account (μ i) i a)) solvent rfl hj k
    (Finset.mem_univ _) (big _ hj) (cost _ hj) previous

theorem separating_rank {o : Orders n} {holder d} (r : Round o holder d) (k a : Fin n)
    (eligible : r.eligible k) (last : d k = (o.names k).length)
    (member : a = k ∨ a ∈ o.names k) :
    position o k a < d k ∨ position o k a = d k ∧ r.after.symm a = k := by
  have le : position o k a ≤ d k := by
    rw [position_eq,last]
    rcases member with rfl|mem
    · simp
    · have ne : a ≠ k := fun eq => o.no_owner k (eq ▸ mem)
      simpa [ne] using List.idxOf_lt_length_iff.mpr mem
  rcases lt_or_eq_of_le le with lt|eq
  · exact Or.inl lt
  · exact Or.inr ⟨eq,r.holder_of_position k eligible last.le a eq⟩

end AzizMackenzie.GoLeftPhysical



