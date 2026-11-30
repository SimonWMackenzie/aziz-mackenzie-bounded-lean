import MainTests
import MainDispute

namespace AzizMackenzie.MainSchedule
open Target Physical ExtractionMarks MeasuredExits MeasureTheory

/-- The actual piece held aside has a requesting delimiter and an agent
who judged it significant at the instant of the stopping test. -/
structure Witness {n} (f : ℝ) (U : Fin n → ℝ) (M : ℕ) (j : Job n) (c : Bundle n) : Prop where
  nonowner : c.marker.agent ≠ j.owner
  requested : j.bonus c.marker.agent < f * U c.marker.agent
  covers : mass c c.marker.agent ≤ j.bonus c.marker.agent
  significant : ∃ i r, (1-(M:ℝ)*f)*U i ≤ r ∧ f*r ≤ mass c i

private theorem nonneg_bundle {n} {v : Profile n} {f j xs ms bs tail}
    (issued : Issued v f j xs ms bs tail) : ∀ t ∈ bs, ∀ i, 0 ≤ mass t i := by
  intro t ht i
  obtain ⟨_,tv,ot,_⟩ := issued.tables.bundle_record t ht
  rw [mass,value_area v i t.table tv ot]
  exact measureReal_nonneg

theorem path_witness {n} {v : Profile n} {f : ℝ} (hf : 0 ≤ f) (M : ℕ) (U : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ U i) {jobs prior xs out} (path : PassPath v f jobs prior xs out) :
    ∀ k, MeasuredExits.Checked v xs → Account f U (fun i => amount i xs) k →
    k+jobs.length*(n-1) ≤ M →
    ∀ rows j before c after tail, out = .dispute rows j before c after tail →
      j ∈ jobs ∧ Witness f U M j c := by
  induction path with
  | finish => intro k chk ac limit rows j before c after tail eq; cases eq
  | @more j js prior xs marks bs tail out issued accepted rest ih =>
    intro k chk ac limit rows job before c after last eq
    have count := issued.count
    have reserve : k + js.length*(n-1) + (n-1) ≤ M := by
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_assoc] using limit
    obtain ⟨_,debited⟩ := accepted.history hf ac (nonneg_bundle issued)
    rw [issued.tail_debit chk.valid chk.ordered] at debited
    obtain ⟨mem,w⟩ := ih (k+bs.length) ⟨issued.tables.tail_sound.1,issued.tables.tail_sound.2⟩
      debited (by omega) rows job before c after last eq
    exact ⟨List.mem_cons_of_mem _ mem,w⟩
  | @mixed j js prior xs marks bs tail before c after issued mixed =>
    intro k chk ac limit rows job prev candidate later last eq
    cases eq
    obtain ⟨shape,spent,⟨i,sig⟩,_⟩ := mixed.history hf ac (nonneg_bundle issued)
    have mem : c ∈ bs := by simp [shape]
    have record := issued.tables.bundle_record c mem
    have req := (requester_iff f j xs c.marker.agent).mp
      (issued.names.mem_iff.mp (List.mem_map.mpr ⟨_,record.1,rfl⟩))
    have count := issued.count
    have reserve : k + js.length*(n-1) + (n-1) ≤ M := by
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_assoc] using limit
    have lengthEq : bs.length = before.length + (after.length+1) := by simp [shape]
    have cap : ((k+before.length:ℕ):ℝ) ≤ M := by exact_mod_cast (show k+before.length ≤ M by omega)
    refine ⟨List.mem_cons_self,req.1,req.2.trans_le (mul_le_mul_of_nonneg_left (ac.upper _) hf),
      delimited_le_bonus issued.tables issued.reports mem,i,_,?_,sig⟩
    have bound := mul_le_mul_of_nonneg_right cap (mul_nonneg hf (nn i))
    linarith [spent.lower i,show (1-(M:ℝ)*f)*U i = U i - (M:ℝ)*(f*U i) by ring]

theorem family_dispute {n N} {v : Profile n} {f : ℝ} (hf : 0 ≤ f) (base : Bases N n)
    (xs : Table n) (chk : MeasuredExits.Checked v xs) {prior j before c after tail}
    (path : PassPath v f (familyJobs base) [] xs (.dispute prior j before c after tail)) :
    ∃ snap owner, j = familyJob base snap owner ∧
      Witness f (fun i => amount i xs) (N*n*(n-1)) j c := by
  obtain ⟨mem,evidence⟩ := path_witness hf (N*n*(n-1)) _ (fun i => nonnegative_remaining v i xs chk)
    path 0 chk (startAccount _ _) (by rw [familyJobs_length]; simp) _ _ _ _ _ _ rfl
  obtain ⟨snap,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨owner,_,rfl⟩ := List.mem_map.mp h
  exact ⟨snap,owner,rfl,evidence⟩

end AzizMackenzie.MainSchedule