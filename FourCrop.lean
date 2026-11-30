import FourTrace

/-! One physical partition per nominal cutter label. A contested label
retains its actual runner-up suffix; every other label remains whole. -/
namespace AzizMackenzie.FourCrop
open Target FourRoundQueries
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table
abbrev Shape := FourShape.Shape
abbrev Score := FourRoundQueries.Score

def entire (xs : Table) : Physical.Result 4 := ⟨[],xs,[]⟩

noncomputable def crop (ls : List Table) (s : Shape) (rank : I → A → Score)
    (order : Fin 2 → Equiv.Perm I) (rs : List (Physical.Result 4)) (a : A) :
    Physical.Result 4 :=
  if slot s 0 = some a then FourTrace.held rank rs (order 0) s a 0
  else if slot s 1 = some a then FourTrace.held rank rs (order 1) s a 1
  else entire (block ls a)

theorem whole_crop (ls : List Table) (s : Shape) (rank : I → A → Score)
    (order : Fin 2 → Equiv.Perm I) (rs : List (Physical.Result 4)) (a : A)
    (ha : a ∈ wholes s) : crop ls s rank order rs a = entire (block ls a) := by
  cases s with
  | direct => simp [crop,slot]
  | single k =>
    have ne := (Finset.mem_erase.mp ha).1.symm
    simp [crop,slot,ne]
  | double k l =>
    have nl := (Finset.mem_erase.mp ha).1.symm
    have nk := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1.symm
    simp [crop,slot,nl,nk]

theorem slot_crop (ls : List Table) (s : Shape) (rank : I → A → Score)
    (valid : FourShape.Valid rank s) (order : Fin 2 → Equiv.Perm I)
    (rs : List (Physical.Result 4)) (j : Fin 2) (a : A) (h : slot s j = some a) :
    crop ls s rank order rs a = FourTrace.held rank rs (order j) s a j := by
  cases s with
  | direct => contradiction
  | single k => fin_cases j <;> simp_all [slot,crop]
  | double k l =>
    have ne : k ≠ l := valid.1
    fin_cases j <;> simp_all [slot,crop]

theorem physical (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (ls : List Table) (s : Shape)
    (valid : FourShape.Valid (score role tie ls) s) (rs : List (Physical.Result 4))
    (answers : List.Forall₂ (FourMarks.Answered P) (six (request role tie ls s)) rs)
    (good : ∀ a, Physical.TableValid (PhysicalTarget.profileVal P) (block ls a)) (a : A) :
    ∃ (i : A) (t : ℝ), Physical.Certified (PhysicalTarget.profileVal P) i
      (block ls a) t (crop ls s (score role tie ls) order rs a) := by
  unfold crop
  split
  next h => exact FourTrace.held_reply P role tie (order 0) ls s 0 a h valid rs answers
  split
  next h => exact FourTrace.held_reply P role tie (order 1) ls s 1 a h valid rs answers
  refine ⟨3,0,?_,good a, .start _,rfl,?_,?_⟩
  · simp [entire,Physical.TableValid]
  · intro j; simp [entire,Physical.amount]
  · simp [entire]

/-- After any full query history, the continuation receives a literal
four-label map to physical prefix/suffix splits. It can assign only these
recorded suffixes, with the prefixes available for the next invocation. -/
noncomputable def run {k : ℕ} (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (xs : Table)
    (next : List Table → Shape → List (Physical.Result 4) → (A → Physical.Result 4) → Program 4 k) :=
  FourRoundQueries.run role tie xs (fun ls s rs =>
      next ls s rs (crop ls s (score role tie ls) order rs))

theorem run_ok {k : ℕ} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (xs : Table)
    (good : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends))
    (next : List Table → Shape → List (Physical.Result 4) → (A → Physical.Result 4) → Program 4 k)
    (post : ∀ ls s rs, ls.length = 4 →
       ResidueGrid.Chain (PhysicalTarget.profileVal P) (role 3)
         (Physical.amount (role 3) xs / 4) xs ls →
       FourShape.Valid (score role tie ls) s →
       List.Forall₂ (FourMarks.Answered P) (six (request role tie ls s)) rs →
       (∀ a, ∃ (i : A) (t : ℝ), Physical.Certified (PhysicalTarget.profileVal P) i
         (block ls a) t (crop ls s (score role tie ls) order rs a)) →
       Verified P (next ls s rs (crop ls s (score role tie ls) order rs))) :
    Verified P (run role tie order xs next) := by
  apply FourRoundQueries.run_ok P role tie xs good ord
  intro ls s rs len chain valid ans
  apply post ls s rs len chain valid ans
  apply physical P role tie order ls s valid rs ans
  intro a
  have bound : a.val < ls.length := by rw [len]; exact a.isLt
  simpa [block,bound] using (chain.valid_ordered ord ls[a.val] (List.getElem_mem bound)).1
end AzizMackenzie.FourCrop

