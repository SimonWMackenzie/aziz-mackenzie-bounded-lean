import FourLedger

/-! The five consecutive Core calls by one cutter. Four snapshots supply
two gaps, then the fifth call reduces the outstanding residue to a size
covered by each of those gaps. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace AzizMackenzie.FourPhase
open Target FourStage FourSelect FourSnapshot FourSequence FourLedger FourInventory
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table

def Fair (a : A → Table) := ∀ i j, raw a i j ≤ raw a i i

noncomputable def Dom (a : A → Table) (r : Table) (i j : A) :=
  raw a i j + Physical.amount i r ≤ raw a i i
noncomputable def Two (a : A → Table) (r : Table) (i : A) := ∃ j k : A,
  j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ Dom a r i j ∧ Dom a r i k

structure Done (P : Profile 4) (c : A) (xs : Table) (a : A → Table) (r : Table) : Prop where
  stage : Stage P xs a r
  fair : Fair a
  two : Two a r c

noncomputable def corrected (X : A → Data) (role : Equiv.Perm A) (hint : Option FourScan.Candidate) :=
  let u := Physical.amount (role 3) (residue (X 3))
  retained X (decision X u hint)

theorem phase (P : Profile 4) (role : Equiv.Perm A) (X : A → Data) (hint : Option FourScan.Candidate)
    (xs : Table) (y : Data) (c0 : Call P role xs (X 0)) (c1 : Call P role (residue (X 0)) (X 1))
    (c2 : Call P role (residue (X 1)) (X 2)) (c3 : Call P role (residue (X 2)) (X 3))
    (c4 : Call P role (residue (X 3)) y) :
    Done P (role 3) xs (append (corrected X role hint) (physicalAward y)) (residue y) := by
  let u := Physical.amount (role 3) (residue (X 3))
  let q := decision X u hint
  have history : Cores P role xs [X 0,X 1,X 2,X 3] (residue (X 3)) :=
    .cons c0 (.cons c1 (.cons c2 (.cons c3 (.nil _))))
  have mem (t : A) : X t ∈ [X 0,X 1,X 2,X 3] := by fin_cases t <;> simp
  have names (t : A) := (history.contains _ (mem t)).2.1
  have real (t : A) := (history.contains _ (mem t)).1
  have bound (t : A) : u ≤ FourGaps.rest (X t) := history.final_le _ (mem t) c3.physical.validLeft c3.physical.ordered
  obtain ⟨distinct,_,fair,j,k,jk,je,ke,vj,vk⟩ := decision_ok P X u hint real bound
  have ren (i j : A) := retained_mass role X q names i j
  change ∀ i j, FourBatch.total _ q.1 (FourScan.asFun q.2) i j ≤ FourBatch.total _ q.1 (FourScan.asFun q.2) i i at fair
  have pay (k : A) (credit : u ≤ 2*(FourBatch.total (fun t => FourExternal.values (X t)) q.1
        (FourScan.asFun q.2) 3 3 - FourBatch.total (fun t => FourExternal.values (X t)) q.1 (FourScan.asFun q.2) 3 k)) :
      Dom (append (corrected X role hint) (physicalAward y)) (residue y) (role 3) (role k) := by
    have shrink := FourGaps.contract P y c4.observed u c4.quarter
    simp only [FourGaps.rest,c4.names] at shrink
    have ef := FourInventory.envy P y c4.observed (role 3) (role k)
    change raw (physicalAward y) (role 3) (role k) ≤ raw (physicalAward y) (role 3) (role 3) at ef
    change raw (append (retained X q) _) _ _ + _ ≤ raw (append (retained X q) _) _ _
    rw [raw_append,raw_append,ren,ren]
    linarith
  refine ⟨(retained_stage P role X q distinct xs c0 c1 c2 c3).compose c4.physical,?_,
    role j,role k,fun e => jk (role.injective e),fun e => je (role.injective e),
    fun e => ke (role.injective e),pay j vj,pay k vk⟩
  intro i j
  obtain ⟨i,rfl⟩ := role.surjective i
  obtain ⟨j,rfl⟩ := role.surjective j
  simp only [raw_append]
  exact add_le_add (by simpa only [corrected,←ren] using fair i j) (FourInventory.envy P y c4.observed _ _)

/-- One continuation receiving the full realized stage. -/
noncomputable def one {k : ℕ} (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (xs : Table) (next : Data → Program 4 k) :=
  FourSelect.run role tie order xs (fun x _ _ => next x)

theorem one_ok {k : ℕ} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (xs : Table) (next : Data → Program 4 k)
    (v : Physical.TableValid (PhysicalTarget.profileVal P) xs) (o : IntervalLists.Ordered (ends xs))
    (post : ∀ x, Call P role xs x → Verified P (next x)) : Verified P (one role tie order xs next) := by
  refine FourRoundQueries.run_ok P role tie xs v o (fun ls s rs => next ⟨role,tie,order,ls,s,rs⟩) ?_
  intro ls s rs len chain pat seen
  let x : Data := ⟨role,tie,order,ls,s,rs⟩
  exact post x (call P x xs o len chain (Data.from_grid P x xs o len chain pat seen))

noncomputable def run {k : ℕ} (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (hint : Option FourScan.Candidate) (xs : Table)
    (next : (A → Table) → Table → Program 4 k) : Program 4 (k+225) :=
  one role tie order xs fun a => one role tie order (residue a) fun b =>
  one role tie order (residue b) fun c => one role tie order (residue c) fun d =>
  one role tie order (residue d) fun e =>
    next (append (corrected (rows a b c d) role hint) (physicalAward e)) (residue e)

theorem run_ok {k : ℕ} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (order : Fin 2 → Equiv.Perm I) (hint : Option FourScan.Candidate) (xs : Table)
    (next : (A → Table) → Table → Program 4 k)
    (v : Physical.TableValid (PhysicalTarget.profileVal P) xs) (o : IntervalLists.Ordered (ends xs))
    (post : ∀ a r, Done P (role 3) xs a r → Verified P (next a r)) :
    Verified P (run role tie order hint xs next) := by
  apply one_ok P role tie order _ _ v o
  intro a ca
  apply one_ok P role tie order _ _ ca.physical.validLeft ca.physical.ordered
  intro b cb
  apply one_ok P role tie order _ _ cb.physical.validLeft cb.physical.ordered
  intro c cc
  apply one_ok P role tie order _ _ cc.physical.validLeft cc.physical.ordered
  intro d cd
  apply one_ok P role tie order _ _ cd.physical.validLeft cd.physical.ordered
  intro e ce
  exact post _ _ (phase P role (rows a b c d) hint xs e ca cb cc cd ce)

end AzizMackenzie.FourPhase


