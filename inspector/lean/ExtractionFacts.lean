import ExtractionPrefix
import ExtractionCustody

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists Set MeasureTheory GoLeftPhysical

theorem Checked.accepted_small {n : ℕ} {f : ℝ} {r : Fin n → ℝ} {ts : List (Bundle n)}
    {o : Outcome n} (checked : Checked f r ts o) (hf : 0 ≤ f)
    (nonneg : ∀ t ∈ ts, ∀ i, 0 ≤ mass t i) :
    ∀ accepted, o = .success accepted → ∀ t ∈ accepted, ∀ i, mass t i < f * r i := by
  induction checked with
  | done => intro a h; cases h; simp
  | stop => intro a h; cases h
  | @debit r t ts outcome small rest ih =>
    intro accepted eq
    cases outcome with
    | dispute before c after => cases eq
    | success xs =>
      cases eq
      intro s hs i
      rcases List.mem_cons.mp hs with rfl|hs
      · exact small i
      · exact (ih (fun b hb => nonneg b (List.mem_cons_of_mem _ hb)) xs rfl s hs i).trans_le
          (mul_le_mul_of_nonneg_left (sub_le_self _ (nonneg t List.mem_cons_self i)) hf)

structure RowFacts {n : ℕ} (p : Profile n) (f : ℝ) (U : Fin n → ℝ) (row : AssignedStrips n) : Prop where
  no_owner : row.job.owner ∉ bundleAgents row.bundles
  unique : (bundleAgents row.bundles).Nodup
  paid : ∀ i ∈ bundleAgents row.bundles, (p.μ i).real
    (stripPrefix (atIndex row.bundles) ((bundleAgents row.bundles).idxOf i + 1)) = row.job.bonus i
  small : ∀ t ∈ row.bundles, ∀ i, (p.μ i).real (area t.table) < f * U i
  large : ∀ i, i ≠ row.job.owner → i ∉ bundleAgents row.bundles → Real.sqrt f * U i ≤ row.job.bonus i

theorem Issued.row_facts {n : ℕ} {p : Profile n} {f : ℝ} {j : Job n} {xs marks bs tail}
    (issued : Issued p f j xs marks bs tail)
    (valid : TableValid (profileVal p) xs)
    (same : Checked f (fun i => amount i xs) bs (.success bs))
    {U : Fin n → ℝ} {k M : ℕ} (ac : Account f U (fun i => amount i xs) k)
    (left : k ≤ M) (pos : ∀ i, 0 < U i) (hf : 0 < f) (fmax : f < 1/2)
    (limit : (M:ℝ)*f < 1/2) (clear : Clear f U j) : RowFacts p f U ⟨j,bs⟩ := by
  have perm : (bundleAgents bs).Perm (requesters f j xs) := issued.tables.names_eq ▸ issued.names
  have vals {t : Bundle n} (ht : t ∈ bs) (i : Fin n) :
      mass t i = (p.μ i).real (area t.table) := by
    obtain ⟨_,v,ord,_⟩ := issued.tables.bundle_record t ht
    exact value_area p i t.table v ord
  have nn := fun t ht i => (vals (t:=t) ht i).ge.trans' measureReal_nonneg
  constructor
  · intro mem
    exact ((requester_iff f j xs _).mp (perm.mem_iff.mp mem)).1 rfl
  · exact perm.nodup_iff.mpr (requesters_unique f j xs)
  · exact issued.marks_paid valid
  · intro t ht i
    rw [←vals ht i]
    exact (same.accepted_small hf.le nn bs rfl t ht i).trans_le (mul_le_mul_of_nonneg_left (ac.upper i) hf.le)
  · intro i diff absent
    rcases (clear i).2 with sm|big
    · have strict := (ac.small_is_legal hf fmax limit left pos i sm).1
      exact False.elim (absent (perm.mem_iff.mpr ((requester_iff f j xs i).mpr ⟨diff,strict⟩)))
    · exact big

theorem finished_jobs {n : ℕ} {p : Profile n} {f : ℝ} {jobs prior xs result}
    (path : PassPath p f jobs prior xs result) : ∀ finished tail, result = .success finished tail →
    finished.map AssignedStrips.job = prior.map AssignedStrips.job ++ jobs := by
  induction path with
  | finish prior xs => intro finished tail eq; cases eq; simp
  | more issued accept next ih =>
    intro finished tail eq
    simpa [List.append_assoc] using ih finished tail eq
  | mixed => intro finished tail eq; cases eq

theorem finished_facts {n : ℕ} {p : Profile n} {f : ℝ} {U : Fin n → ℝ} {M : ℕ}
    (pos : ∀ i, 0 < U i) (hf : 0 < f) (fmax : f < 1/2) (limit : (M:ℝ)*f < 1/2)
    {jobs prior xs out} (path : PassPath p f jobs prior xs out)
    (clear : ∀ j ∈ jobs, Clear f U j) (old : ∀ row ∈ prior, RowFacts p f U row)
    (valid : TableValid (profileVal p) xs) (ord : Ordered (xs.map Cell.ends))
    {k : ℕ} (ac : Account f U (fun i => amount i xs) k) (room : k + jobs.length*(n-1) ≤ M) :
    ∀ rows tail, out = .success rows tail → ∀ r ∈ rows, RowFacts p f U r := by
  induction path generalizing k with
  | finish => intro rows tail eq; cases eq; exact old
  | mixed => intro rows tail eq; cases eq
  | @more j js prior xs marks bs tail out issued accept next ih =>
    have reserve : k + js.length*(n-1) + (n-1) ≤ M := by
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_assoc] using room
    have now := issued.row_facts valid accept ac (by omega) pos hf fmax limit (clear j List.mem_cons_self)
    have nn (t : Bundle n) (ht : t ∈ bs) (i : Fin n) : 0 ≤ mass t i := by
      obtain ⟨_,v,ot,_⟩ := issued.tables.bundle_record t ht
      rw [mass,value_area p i t.table v ot]
      exact measureReal_nonneg
    obtain ⟨_,advanced⟩ := accept.history hf.le ac nn
    rw [issued.tail_debit valid ord] at advanced
    have count := issued.count
    apply ih (fun j hj => clear j (List.mem_cons_of_mem _ hj)) _ issued.tables.tail_sound.1
      issued.tables.tail_sound.2 advanced (by omega)
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact old r h
    · obtain rfl := List.mem_singleton.mp h
      exact now
end AzizMackenzie.ExtractionMarks

