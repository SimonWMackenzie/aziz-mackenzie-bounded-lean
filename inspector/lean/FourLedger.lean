import FourBatch
import FourSequence

/-! Relate the numerical correction among four rows to the specific
physical bundles it reallocates. All rows use one fixed cutter. -/
namespace AzizMackenzie.FourLedger
open Target FourStage FourSequence FourSnapshot FourSelect FourExternal
abbrev A := Fin 4
abbrev Table := FourMarks.Table
def rows (x y z w : Data) : A → Data := ![x,y,z,w]

noncomputable def decision (X : A → Data) (u : ℝ) (hint : Option FourScan.Candidate) :=
  FourBatch.choose (fun t => values (X t)) (fun t => full (X t)) u hint

theorem decision_ok (P : Profile 4) (X : A → Data) (u : ℝ) (hint : Option FourScan.Candidate)
    (real : ∀ t, (X t).Realized P) (bounded : ∀ t, u ≤ FourGaps.rest (X t)) :
    let c := decision X u hint
    FourScan.distinct c.2 = true ∧
      FourBatch.Good (fun t => values (X t)) (fun t => full (X t)) u c.1 (FourScan.asFun c.2) := by
  apply FourBatch.choose_ok
  apply FourBatch.feasible _ _ _ (fun t => FourGaps.significant (X t))
  · exact fun t => original_ef P _ (real t)
  · exact fun t => cutter_has_whole P _ (real t)
  · exact fun t => have_other_whole P _ (real t)
  · exact fun t => incoming P _ (real t)
  · exact fun t => cutter_pref P _ (real t)
  · exact fun t => (bounded t).trans (FourGaps.significant_half P _ (real t))
  · exact fun pos t => (FourGaps.significant_partial P _ (real t) (pos.trans_le (bounded t))).2

def change (q : FourScan.Candidate) (t : A) : A → A :=
  if t=q.1 then FourScan.asFun q.2 else id

theorem change_bij (q : FourScan.Candidate) (ok : FourScan.distinct q.2 = true) (t : A) :
    Function.Bijective (change q t) := by
  by_cases eq : t = q.1
  · simp only [change,if_pos eq]
    have h := FourScan.assigned q.2 ok
    exact ⟨FourSupport.injective_of_assignment h, fun j => ⟨(h j).choose,(h j).choose_spec.1⟩⟩
  · simpa only [change,if_neg eq] using (Function.bijective_id : Function.Bijective (id : A → A))

noncomputable def share (x : Data) (q : FourScan.Candidate) (t : A) : A → Table :=
  physicalAward x ∘ x.role ∘ change q t ∘ x.role.symm

theorem share_stage {P : Profile 4} {before : Table} {x : Data} {q : FourScan.Candidate}
    (t : A) (s : Stage P before (physicalAward x) (residue x)) (ok : FourScan.distinct q.2 = true) :
    Stage P before (share x q t) (residue x) :=
  s.apply_permutation _ (x.role.bijective.comp ((change_bij q ok t).comp x.role.symm.bijective))

noncomputable def retained (X : A → Data) (q : FourScan.Candidate) : A → Table :=
  append (append (append (share (X 0) q 0) (share (X 1) q 1)) (share (X 2) q 2)) (share (X 3) q 3)

theorem share_mass (X : A → Data) (q : FourScan.Candidate) (t i j : A) :
    raw (share (X t) q t) ((X t).role i) ((X t).role j) =
      FourBatch.adjusted (fun s => values (X s)) q.1 (FourScan.asFun q.2) t i j := by
  by_cases e : t = q.1 <;>
    simp [raw,share,change,e,FourBatch.adjusted,values,Data.v,FourCoordinates.valued,physicalAward]

theorem raw_append (a b : A → Table) (i j : A) : raw (append a b) i j = raw a i j + raw b i j := FourSets.append_masses i _ _

theorem retained_mass (role : Equiv.Perm A) (X : A → Data) (q : FourScan.Candidate)
    (names : ∀ t, (X t).role = role) (i j : A) :
    raw (retained X q) (role i) (role j) =
      FourBatch.total (fun t => values (X t)) q.1 (FourScan.asFun q.2) i j := by
  have each (t : A) := share_mass X q t i j
  simp only [names] at each
  simp only [retained,raw_append,each,FourBatch.total,Fin.sum_univ_four]
  <;> ring

theorem retained_stage (P : Profile 4) (role : Equiv.Perm A) (X : A → Data)
    (q : FourScan.Candidate) (ok : FourScan.distinct q.2 = true) (xs : Table)
    (c0 : Call P role xs (X 0)) (c1 : Call P role (residue (X 0)) (X 1))
    (c2 : Call P role (residue (X 1)) (X 2)) (c3 : Call P role (residue (X 2)) (X 3)) :
    Stage P xs (retained X q) (residue (X 3)) :=
  (((share_stage 0 c0.physical ok).compose (share_stage 1 c1.physical ok)).compose
    (share_stage 2 c2.physical ok)).compose (share_stage 3 c3.physical ok)

end AzizMackenzie.FourLedger

