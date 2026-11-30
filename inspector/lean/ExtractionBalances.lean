import ExtractionScan

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut Set MeasureTheory
variable {n : ℕ}

private theorem split_residue {R : Set ℝ} {lo hi : ℝ} (le : lo ≤ hi) :
    (R ∩ Ioc lo hi) ∪ (R ∩ Ioi hi) = R ∩ Ioi lo := by
  ext z
  constructor
  · rintro (⟨hz,hl,_⟩|⟨hz,hh⟩)
    · exact ⟨hz,hl⟩
    · exact ⟨hz,le.trans_lt hh⟩
  · rintro ⟨hz,hl⟩
    exact (le_or_gt z hi).elim (fun hh => Or.inl ⟨hz,hl,hh⟩) (fun hh => Or.inr ⟨hz,hh⟩)

theorem Carved.balance {p : Profile n} {R : Set ℝ} {lo ms bs tail}
    (build : Carved p R lo ms bs tail) (meas : MeasurableSet R)
    (starts : ∀ m ∈ ms, lo ≤ m.endpoint)
    (sort : ms.Pairwise (fun a b => a.endpoint ≤ b.endpoint)) (j : Fin n) :
    (bs.map (fun t => mass t j)).sum + amount j tail = (p.μ j).real (R ∩ Ioi lo) := by
  letI := p.finite j
  induction build with
  | nil valid ord geom => simp [value_area p j _ valid ord, geom]
  | @cons lo m ms xs bs tail valid ord geom rest ih =>
    have first := starts m List.mem_cons_self
    have sorted := List.pairwise_cons.mp sort
    have later := ih sorted.1 sorted.2
    have head := (value_area p j xs valid ord).trans (congrArg (p.μ j).real geom)
    have sep : Disjoint (R ∩ Ioc lo m.endpoint) (R ∩ Ioi m.endpoint) :=
      disjoint_left.mpr fun y a b => (not_lt_of_ge (show y ≤ m.endpoint from a.2.2)) b.2
    have comb := measureReal_union (μ := p.μ j) sep (meas.inter measurableSet_Ioi)
    rw [split_residue first] at comb
    change (amount j xs + (bs.map (fun t => mass t j)).sum) + amount j tail =
      (p.μ j).real (R ∩ Ioi lo)
    rw [add_assoc,later,head,comb]

theorem Carved.tail_sound {p : Profile n} {R : Set ℝ} {lo ms bs tail}
    (build : Carved p R lo ms bs tail) :
    TableValid (profileVal p) tail ∧ IntervalLists.Ordered (tail.map Cell.ends) := by
  induction build with
  | nil valid ord _ => exact ⟨valid,ord⟩
  | cons _ _ _ _ ih => exact ih

def spendMass (r : Fin n → ℝ) : List (Bundle n) → Fin n → ℝ
  | [] => r
  | t::ts => spendMass (fun j => r j-mass t j) ts

theorem spent_eq (r : Fin n → ℝ) (xs : List (Bundle n)) (j : Fin n) :
    spendMass r xs j = r j - (xs.map (fun t => mass t j)).sum := by
  induction xs generalizing r with
  | nil => simp [spendMass]
  | cons t ts ih => rw [spendMass,ih]; simp; ring

def history {f : ℝ} {U : Fin n → ℝ} (k : ℕ) (r : Fin n → ℝ) (ts : List (Bundle n)) :
    Outcome n → Prop
  | .success accepted => ts = accepted ∧ Account f U (spendMass r accepted) (k+accepted.length)
  | .dispute before c rest =>
    ts = before ++ c :: rest ∧ Account f U (spendMass r before) (k+before.length) ∧
    (∃ j, f*spendMass r before j ≤ mass c j) ∧
    mass c c.marker.agent < f*spendMass r before c.marker.agent

theorem Checked.history {f : ℝ} {U r : Fin n → ℝ} {k : ℕ} {ts : List (Bundle n)} {o}
    (h : Checked f r ts o) (hf : 0 ≤ f) (acc : Account f U r k)
    (nn : ∀ t ∈ ts, ∀ j, 0 ≤ mass t j) : history (f:=f) (U:=U) k r ts o := by
  induction h generalizing k with
  | done r => exact ⟨rfl,by simpa [spendMass] using acc⟩
  | stop sig delim => exact ⟨rfl,by simpa [spendMass] using acc,sig,delim⟩
  | @debit r t ts o small rest ih =>
    have tail := ih (acc.debit hf (nn t List.mem_cons_self) small)
      (fun x hx => nn x (List.mem_cons_of_mem _ hx))
    cases o with
    | success accepted =>
      obtain ⟨shape,eq⟩ := tail
      refine ⟨congrArg (List.cons t) shape,?_⟩
      simpa [spendMass, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using eq
    | dispute before c rs =>
      obtain ⟨shape,eq,sig,delim⟩ := tail
      refine ⟨congrArg (List.cons t) shape,?_,sig,delim⟩
      simpa [spendMass, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using eq

end AzizMackenzie.ExtractionMarks

