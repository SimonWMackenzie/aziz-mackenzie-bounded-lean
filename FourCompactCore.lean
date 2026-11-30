import FourView
import FourCollect
import FourCheapGrid

/-! A 24-query physical four-agent Core. Perform the six candidate cuts
before recording either surviving boundary. Queries and choices depend
only on the known cache and earlier replies. -/
namespace AzizMackenzie.FourCompactCore
open Target FourProbe FourRoundQueries FourSnapshot FourSelect FourView FourSequence
abbrev A := Fin 4
abbrev I := Fin 3
abbrev J := Fin 2
abbrev Shape := FourShape.Shape
abbrev Table := FourMarks.Table
abbrev R := Physical.Result 4

def tentative (f : I → J → Probe) := fun i j => sample (f i j)
def filled (f : I → J → Probe) (winner : J → I) (kept : J → R) (i : I) (j : J) :=
  if i=winner j then kept j else sample (f i j)

noncomputable def retain {k} (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (order : J → Equiv.Perm I)
    (ls : List Table) (s : Shape) (f : I → J → Probe) (next : Data → Program 4 k) : Program 4 (k+6) :=
  let w := selected (score role tie ls) s order (tentative f)
  record (f (w 0) 0) (fun a => record (f (w 1) 1) (fun b =>
    next ⟨role,tie,order,ls,s,six (filled f w ![a,b])⟩))

theorem retain_ok {k} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : J → Equiv.Perm I) (ls : List Table) (s : Shape) (f : I → J → Probe)
    (ok : ∀ i j, FourCollect.Valid P (request role tie ls s i j) (f i j)) (next : Data → Program 4 k)
    (post : ∀ x, Same x (⟨role,tie,order,ls,s,six (fun i j => actual P (f i j))⟩ : Data) → Verified P (next x)) :
    Verified P (retain role tie order ls s f next) := by
  let v := score role tie ls
  let w := selected v s order (tentative f)
  let known := fun j => actual P (f (w j) j)
  let observed := filled f w known
  have consistent (i : I) (j : J) : FourMarks.pos (observed i j) = FourMarks.pos (sample (f i j)) := by
    by_cases e : i=w j
    · subst i; simpa [observed,filled,known,actual] using (ok _ j).constant (masses P (f (w j) j))
    · simp [observed,filled,e]
  have pick (j : J) : selected v s order observed j = w j := by
    unfold w selected
    cases e : slot s j with
    | none => rfl
    | some a => exact (ordering _ _ _ _ (fun i => consistent i j)).2
  have same := image role tie order ls s observed (fun i j => actual P (f i j))
    (fun i j => (consistent i j).trans ((ok i j).constant _).symm)
    (fun j => by rw [pick]; simp [observed,filled,known])
  have pair : (![known 0,known 1] : J → R) = known := by funext j; fin_cases j <;> rfl
  let endAt := fun (a b : R) => next (⟨role,tie,order,ls,s,six (filled f w ![a,b])⟩ : Data)
  refine record_ok P _ _ _ _ (ok (w 0) 0) (fun a => record (f (w 1) 1) (endAt a)) ?_
  refine record_ok P _ _ _ _ (ok (w 1) 1) (endAt (known 0)) ?_
  change Verified P (next ⟨role,tie,order,ls,s,six (filled f w ![known 0,known 1])⟩)
  apply post
  rw [pair]; exact same

noncomputable def run {k} (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (order : J → Equiv.Perm I)
    (xs : Table) (next : Data → Program 4 k) : Program 4 (k+24) :=
  FourCheapGrid.equalParts (role 3) 3 xs (fun ls =>
    let s := FourShape.coreShape (score role tie ls)
    FourCollect.collect (request role tie ls s) (fun f => retain role tie order ls s f next))

theorem run_ok {k} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : J → Equiv.Perm I) (xs : Table) (next : Data → Program 4 k)
    (tbl : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends))
    (post : ∀ x y, Same x y → Call P role xs y → Verified P (next x)) :
    Verified P (run role tie order xs next) := by
  apply FourCheapGrid.equalParts_ok P (role 3) 3 xs tbl
  intro ls len chain
  let rank := score role tie ls
  let s := FourShape.coreShape rank
  have legal : ∀ i j, FourMarks.Legal P (request role tie ls s i j) := by
    have v := FourRoundQueries.requests_legal P role tie ls s (fun a => by
      have h : a.val < ls.length := by rw [len]; exact a.isLt
      simpa [block,h] using chain.valid_ordered ord ls[a.val] (List.getElem_mem h))
    intro i j
    apply v
    fin_cases i <;> fin_cases j <;> simp [six]
  apply FourCollect.collect_ok P _ legal
  intro f h
  apply retain_ok P _ _ _ _ _ _ h
  intro x same
  let y : Data := ⟨role,tie,order,ls,s,six (fun i j => actual P (f i j))⟩
  have patt : FourShape.Valid rank s := FourShape.coreShape_ok _ (score_injective role tie ls)
  have chain' : ResidueGrid.Chain (PhysicalTarget.profileVal P) (role 3)
      (Physical.amount (role 3) xs/4) xs ls := by convert chain using 1 <;> norm_num
  have real := Data.from_grid P y xs ord len chain' patt (FourCollect.six_answered P _ f legal h)
  exact post x y same (call P y xs ord len chain' real)
end AzizMackenzie.FourCompactCore

