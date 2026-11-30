import MarkedGeometry
import SubCoreProgram
import ResidueGrid

/-! Decode the actual record identifiers returned by SubCore. Every
component of every returned holding and of the residue carries its
recorded value for all observers. -/
namespace AzizMackenzie.SubCoreMachine

open Target Records SuffixCut
variable {n b : ℕ}

noncomputable def materialize (tables : Id n → Table n) (w : World n)
    (k : Id n) (r : ℕ) : Table n × Table n :=
  MarkedGeometry.splitAt (w.records.endpoint r) (fun i => (ofLex (w.records.score i r)).1)
    (tables k)

theorem materialize_ok (v : Profile n) (tables : Id n → Table n) (w : World n) (k : Id n)
    (r : ℕ) (hr : r ∈ w.records.chain k) (live : Valid w.records (RecordQuery.physical v tables))
    (valid : Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (ord : IntervalLists.Ordered ((tables k).map Physical.Cell.ends)) :
    MarkedGeometry.Pieces v (tables k) (w.records.endpoint r)
      (materialize tables w k r).1 (materialize tables w k r).2 :=
  MarkedGeometry.splitAt_ok v _ _ _ valid ord (live.realizes k r hr)

structure PhysicalReply (n : ℕ) where
  cutterLabel : Id n
  assigned : Id n → Table n
  residue : Table n
  subcore : Reply n

noncomputable def decode (cutter : Id n) (tables : Id n → Table n) (r : Reply n) :
    Option (PhysicalReply n) := do
  let k ← (List.finRange n).find? (fun l => !occupied r.hands l)
  let byAgent := fun i => (r.hands.find? (·.agent == i)).map
    (fun h => (materialize tables r.world h.label h.record).2)
  let waste := fun l =>
    match r.hands.find? (·.label == l) with
    | some h => (materialize tables r.world l h.record).1
    | none => if l = k then [] else tables l
  return ⟨k,(fun i => if i = cutter then tables k else (byAgent i).getD []),
    (List.finRange n).flatMap waste,r⟩

noncomputable def measuredCore (cutter : Id n) (sortedResidue : Table n)
    (onFailure : Failure → Program n b) (next : PhysicalReply n → Program n b) :=
  ResidueGrid.equalParts cutter (n-1) sortedResidue fun pieces =>
    let labels := fun k : Id n => pieces[k.val]?.getD []
    core cutter labels onFailure fun r =>
      match decode cutter labels r with
      | none => onFailure .noFreeLabel
      | some out => next out

end AzizMackenzie.SubCoreMachine
