import ExtractionBatch

/-! The two extraction tests are made on the same pre-removal residue.
Once a significant candidate appears, the procedure returns that actual
marked strip, all previous acceptances and the remaining unsplit batch. -/
namespace AzizMackenzie.ExtractionMarks
open Physical PhysicalTarget SuffixCut Target Set MeasureTheory

variable {n : ℕ}

def mass (s : Bundle n) (i : Fin n) := amount i s.table

structure Account (f : ℝ) (U r : Fin n → ℝ) (k : ℕ) : Prop where
  upper : ∀ i, r i ≤ U i
  lower : ∀ i, U i - (k : ℝ) * (f * U i) ≤ r i

theorem startAccount (f : ℝ) (U : Fin n → ℝ) : Account f U U 0 := by
  constructor <;> intro i <;> simp

theorem Account.debit {f : ℝ} {U r x : Fin n → ℝ} {k : ℕ} (a : Account f U r k)
    (hf : 0 ≤ f) (hx : ∀ i, 0 ≤ x i) (small : ∀ i, x i < f * r i) :
    Account f U (fun i => r i - x i) (k+1) := by
  constructor
  · intro i
    exact (sub_le_self _ (hx i)).trans (a.upper i)
  · intro i
    have h := (small i).le.trans (mul_le_mul_of_nonneg_left (a.upper i) hf)
    have prev := a.lower i
    push_cast
    linarith

theorem Account.small_is_legal {f : ℝ} {U r : Fin n → ℝ} {k M : ℕ}
    (a : Account f U r k) (hf : 0 < f) (maxF : f < 1/2)
    (budget : (M : ℝ)*f < 1/2) (used : k ≤ M) (pos : ∀ i, 0 < U i)
    (i : Fin n) {b : ℝ} (bsmall : b ≤ f^2 * U i) :
    b < f*r i ∧ b ≤ r i := by
  have num : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast used
  have spent := (mul_le_mul_of_nonneg_right num hf.le).trans_lt budget
  have lower := a.lower i
  have keep : f * U i < r i := by
    have diff := mul_lt_mul_of_pos_right (show f < 1 - (k:ℝ)*f by linarith) (pos i)
    nlinarith
  have hpos : 0 ≤ r i := (mul_nonneg hf.le (pos i).le).trans keep.le
  have strict := mul_lt_mul_of_pos_left keep hf
  have one : f*r i ≤ 1*r i := mul_le_mul_of_nonneg_right (by linarith) hpos
  constructor <;> nlinarith

theorem Account.large_stays_significant {f : ℝ} {U r : Fin n → ℝ} {k : ℕ}
    (a : Account f U r k) (hf : 0 ≤ f) (hf1 : f ≤ 1) (pos : ∀ i, 0 ≤ U i)
    (i : Fin n) {bonus : ℝ} (large : Real.sqrt f * U i ≤ bonus) : f*r i ≤ bonus := by
  have leRoot : f ≤ Real.sqrt f := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hf (sub_nonneg.mpr hf1)]
  exact ((mul_le_mul_of_nonneg_left (a.upper i) hf).trans
    (mul_le_mul_of_nonneg_right leRoot (pos i))).trans large

theorem Carved.bundle_record {p : Profile n} {R : Set ℝ} {lo ms bs last}
    (h : Carved p R lo ms bs last) :
    ∀ t ∈ bs, t.marker ∈ ms ∧ TableValid (profileVal p) t.table ∧
      IntervalLists.Ordered (t.table.map Cell.ends) ∧ area t.table ⊆ R ∩ Iic t.marker.endpoint := by
  induction h with
  | nil => simp
  | @cons lo m ms xs bs last valid ord geom rest ih =>
    intro t mem
    rcases List.mem_cons.mp mem with rfl|mem
    · refine ⟨List.mem_cons_self,valid,ord,?_⟩
      intro z hz
      rw [geom] at hz
      exact ⟨hz.1,hz.2.2⟩
    · obtain ⟨hm,hv,ho,ha⟩ := ih t mem
      exact ⟨List.mem_cons_of_mem _ hm,hv,ho,ha⟩

theorem delimited_le_bonus {p : Profile n} {xs : Table n} {b : Fin n → ℝ} {lo ms bs last}
    (h : Carved p (area xs) lo ms bs last) (reports : ∀ m ∈ ms, Exact p xs b m)
    {t : Bundle n} (mem : t ∈ bs) : mass t t.marker.agent ≤ b t.marker.agent := by
  let j := t.marker.agent
  letI := p.finite j
  obtain ⟨hm,hv,ho,sub⟩ := h.bundle_record t mem
  have record := reports t.marker hm
  exact (value_area p j t.table hv ho).le.trans
    ((measureReal_mono (μ := p.μ j) sub).trans_eq ((record.2.1 j).symm.trans record.1))

inductive Outcome (n : ℕ) where
  | success (accepted : List (Bundle n))
  | dispute (accepted : List (Bundle n)) (candidate : Bundle n) (later : List (Bundle n))

def Outcome.prepend (s : Bundle n) : Outcome n → Outcome n
  | .success xs => .success (s::xs)
  | .dispute xs c rest => .dispute (s::xs) c rest

noncomputable def inspect (f : ℝ) (r : Fin n → ℝ) : List (Bundle n) → Outcome n
  | [] => .success []
  | t::ts => if ∀ i, mass t i < f*r i then
      (inspect f (fun i => r i - mass t i) ts).prepend t
    else .dispute [] t ts

inductive Checked (f : ℝ) : (Fin n → ℝ) → List (Bundle n) → Outcome n → Prop where
  | done (r) : Checked f r [] (.success [])
  | debit {r t ts o} (small : ∀ i, mass t i < f*r i)
      (rest : Checked f (fun i => r i - mass t i) ts o) : Checked f r (t::ts) (o.prepend t)
  | stop {r t ts} (significant : ∃ i, f*r i ≤ mass t i)
      (delimiter : mass t t.marker.agent < f*r t.marker.agent) :
      Checked f r (t::ts) (.dispute [] t ts)

theorem inspect_ok {f : ℝ} {U : Fin n → ℝ} {M : ℕ} (hf : 0 < f) (maxF : f < 1/2)
    (budget : (M:ℝ)*f < 1/2) (positive : ∀ i, 0 < U i) (ts : List (Bundle n))
    (bounded : ∀ t ∈ ts, mass t t.marker.agent ≤ f^2*U t.marker.agent)
    (nonneg : ∀ t ∈ ts, ∀ i, 0 ≤ mass t i) {k : ℕ} {r : Fin n → ℝ}
    (account : Account f U r k) (room : k+ts.length ≤ M) :
    Checked f r ts (inspect f r ts) := by
  classical
  induction ts generalizing k r with
  | nil => exact .done _
  | cons t ts ih =>
    by_cases small : ∀ i, mass t i < f*r i
    · rw [inspect,if_pos small]
      apply Checked.debit small
      apply ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
        (fun a ha => nonneg a (List.mem_cons_of_mem _ ha))
        (account.debit hf.le (nonneg t List.mem_cons_self) small)
      simp only [List.length_cons] at room
      omega
    · rw [inspect,if_neg small]
      apply Checked.stop
      · simpa only [not_forall, not_lt] using small
      · exact (account.small_is_legal hf maxF budget (by omega) positive _
          (bounded t List.mem_cons_self)).1

end AzizMackenzie.ExtractionMarks

