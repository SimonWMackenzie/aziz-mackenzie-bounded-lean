import ExtractionAttempt
import ExtractionBalances

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists Set MeasureTheory
variable {n : ℕ}

structure Issued (p : Profile n) (f : ℝ) (j : Job n) (xs : Table n)
    (marks : List (Mark n)) (bundles : List (Bundle n)) (tail : Table n) : Prop where
  names : (marks.map Mark.agent).Perm (requesters f j xs)
  sorted : marks.Pairwise (fun a b => a.endpoint ≤ b.endpoint)
  nonneg : ∀ m ∈ marks, 0 ≤ m.endpoint
  reports : ∀ m ∈ marks, Exact p xs j.bonus m
  tables : Carved p (area xs) 0 marks bundles tail

theorem Carved.length_eq {p : Profile n} {R : Set ℝ} {lo ms bs last}
    (h : Carved p R lo ms bs last) : bs.length = ms.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simpa using ih

theorem Issued.count {p : Profile n} {f : ℝ} {j : Job n} {xs ms bs tail}
    (h : Issued p f j xs ms bs tail) : bs.length ≤ n-1 := by
  have len := h.names.length_eq
  rw [List.length_map] at len
  exact (h.tables.length_eq.trans len).le.trans (requester_count f j xs)

theorem Issued.tail_debit {p : Profile n} {f : ℝ} {j : Job n} {xs ms bs tail}
    (h : Issued p f j xs ms bs tail) (v : TableValid (profileVal p) xs)
    (ord : Ordered (xs.map Cell.ends)) :
    spendMass (fun i => amount i xs) bs = fun i => amount i tail := by
  funext i
  have balance := h.tables.balance (area_meas xs) h.nonneg h.sorted i
  rw [Set.inter_eq_left.mpr (area_pos v),←value_area p i xs v ord] at balance
  rw [spent_eq]
  linarith

/-- A path records actual returned physical tables and the order in which candidates
were inspected. A disputed path ends on the first mixed strip of its label. -/
inductive PassPath (p : Profile n) (f : ℝ) :
    List (Job n) → List (AssignedStrips n) → Table n → PassResult n → Prop where
  | finish (prior xs) : PassPath p f [] prior xs (.success prior xs)
  | more {j js prior xs marks bundles tail out}
      (issued : Issued p f j xs marks bundles tail)
      (accepted : Checked f (fun i => amount i xs) bundles (.success bundles))
      (next : PassPath p f js (prior ++ [⟨j,bundles⟩]) tail out) :
      PassPath p f (j::js) prior xs out
  | mixed {j js prior xs marks bundles tail before c after}
      (issued : Issued p f j xs marks bundles tail)
      (mixed : Checked f (fun i => amount i xs) bundles (.dispute before c after)) :
      PassPath p f (j::js) prior xs (.dispute prior j before c after tail)

def Clear {n : ℕ} (f : ℝ) (U : Fin n → ℝ) (j : Job n) : Prop :=
  ∀ i, 0 ≤ j.bonus i ∧ (j.bonus i ≤ f^2*U i ∨ Real.sqrt f * U i ≤ j.bonus i)

theorem attempt_ok {b : ℕ} (p : Profile n) (f : ℝ)
    (hf : 0 < f) (maxF : f < 1/2) (U : Fin n → ℝ) (positive : ∀ i, 0 < U i)
    (M : ℕ) (limit : (M:ℝ)*f < 1/2) (jobs : List (Job n))
    (cleared : ∀ j ∈ jobs, Clear f U j)
    (prior : List (AssignedStrips n)) (xs : Table n)
    (v : TableValid (profileVal p) xs) (ord : Ordered (xs.map Cell.ends))
    (k : ℕ) (account : Account f U (fun i => amount i xs) k)
    (enough : k + jobs.length*(n-1) ≤ M)
    (next : PassResult n → Program n b)
    (finish : ∀ result, PassPath p f jobs prior xs result → Verified p (next result)) :
    Verified p (attempt f next jobs prior xs) := by
  induction jobs generalizing prior xs k with
  | nil => exact finish _ (.finish _ _)
  | cons j js ih =>
    have gap := cleared j List.mem_cons_self
    have reserve : k + js.length*(n-1) + (n-1) ≤ M := by
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_assoc] using enough
    have small {i : Fin n} (req : i ∈ requesters f j xs) : j.bonus i ≤ f^2*U i := by
      rcases (gap i).2 with low|large
      · exact low
      · have sig := account.large_stays_significant hf.le (by linarith)
          (fun i => (positive i).le) i large
        exact False.elim ((not_lt_of_ge sig) ((requester_iff f j xs i).mp req).2)
    have legal : ∀ i ∈ requesters f j xs, 0 ≤ j.bonus i ∧ j.bonus i ≤ amount i xs := by
      intro i req
      exact ⟨(gap i).1,(account.small_is_legal hf maxF limit (by omega) positive i (small req)).2⟩
    unfold attempt oneJob
    apply embedBudget_ok
    apply batch_ok p xs v ord j.bonus _ legal
    intro marks bundles tail perm sorted starts reports tables
    let issued : Issued p f j xs marks bundles tail := ⟨perm,sorted,starts,reports,tables⟩
    have cnt := issued.count
    have limited (t : Bundle n) (ht : t ∈ bundles) :
        mass t t.marker.agent ≤ f^2*U t.marker.agent := by
      have recd := tables.bundle_record t ht
      have req := perm.mem_iff.mp (List.mem_map.mpr ⟨t.marker,recd.1,rfl⟩)
      exact (delimited_le_bonus tables reports ht).trans (small req)
    have nn (t : Bundle n) (ht : t ∈ bundles) (i : Fin n) : 0 ≤ mass t i := by
      obtain ⟨_,tv,ot,_⟩ := tables.bundle_record t ht
      rw [mass,value_area p i t.table tv ot]
      exact measureReal_nonneg
    have scan := inspect_ok hf maxF limit positive bundles limited nn account (by omega)
    cases result : inspect f (fun i => amount i xs) bundles with
    | success accepted =>
      rw [result] at scan
      obtain ⟨shape,ac⟩ := scan.history hf.le account nn
      subst accepted
      rw [issued.tail_debit v ord] at ac
      obtain ⟨vt,ot⟩ := tables.tail_sound
      apply ih (fun a ha => cleared a (List.mem_cons_of_mem _ ha)) _ tail vt ot
        (k+bundles.length) ac (by omega)
      exact fun out path => finish out (.more issued scan path)
    | dispute before c after =>
      rw [result] at scan
      exact embedBudget_ok _ (finish _ (.mixed issued scan))

end AzizMackenzie.ExtractionMarks

