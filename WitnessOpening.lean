import WitnessMarkingRow
import SubCorePrices

namespace AzizMackenzie.WitnessCost
open Target SubCoreMachine Records Records.ContestBatch

private def ticket {n} (f : Call n) (i : Fin n) : Hand n := ⟨i,i,f.margin i⟩

/-- Insert consecutive distinct strict favourites into the actual stage loop.
No marking instruction occurs before the conflicting arrival. -/
theorem take_favorites {n} (child : Run n) (w : World n) (f : Call n) (xs : List (Fin n))
    (rest : List (Fin n)) (held : List (Hand n)) (distinct : xs.Nodup)
    (clear : ∀ i ∈ xs, i ∉ held.map Hand.label)
    (fav : ∀ i ∈ xs, favorite w i f.margin f.labels = some i) :
    stages child w f (xs++rest) ⟨w,held⟩ =
      stages child w f rest ⟨w,xs.reverse.map (ticket f) ++ held⟩ := by
  induction xs generalizing held with
  | nil => simp
  | cons i is ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp distinct
    have free : occupied held i = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => clear _ List.mem_cons_self (occupied_iff.mp h)
    simp only [List.cons_append,stages,stage,fav i List.mem_cons_self,free,Bool.not_false,if_true,Script.bind]
    rw [ih _ nd]
    · simp [ticket,List.reverse_cons,List.map_append,List.append_assoc]
    · intro j mem
      simp only [List.map_cons,List.mem_cons,not_or]
      exact ⟨fun e => off (e ▸ mem),clear _ (List.mem_cons_of_mem _ mem)⟩
    · exact fun j hj => fav _ (List.mem_cons_of_mem _ hj)

noncomputable def openingBook {n} (w : World n) (f : Call n) (held : List (Hand n)) :
    Book n :=
  let marked := owners w held
  let free := f.labels.filter (fun l => !occupied held l)
  ⟨marked.d,marked.records,stageTarget marked f free,[]⟩

/-- The first row is part of the actual compiled contest, even if the
recursive continuation later runs a different number of queries. -/
theorem first_contest {n b R} (cs : Fin n → Physical.Cell n) (w : World n) (f : Call n)
    (child : Run n) (held : List (Hand n)) (last top first : Fin n)
    (hits : favorite w last f.margin f.labels = some top) (occupiedTop : occupied held top = true)
    (margins : f.margin = fun k => 2*k.val)
    (others : List (Fin n)) (order : f.agents.filter (fun a => a==last || hasAgent held a) = first::others)
    (labels : List (Fin n)) (offered : f.labels.filter (occupied held) = labels) (nd : labels.Nodup)
    (fit : (first::others).length*labels.length ≤ n*n)
    (fresh : ∀ k ∈ labels, Fresh first k cs (openingBook w f held))
    (error : Failure → Program n b) (next : R → Program n b) (fuel : ℕ) (more : Reply n → Script n R) :
    Pays (labels.length*(n+1))
      (compile (fun l => [cs l]) error next (fuel+1) ((stage child w f w held last).bind more)) := by
  simp only [stage,hits,occupiedTop,Bool.not_true,Bool.false_eq_true,if_false,Script.bind,compile,order,offered]
  have fits : ((first::others).product labels).length≤n*n := (List.length_product _ _).trans_le fit
  rw [dif_pos fits]
  apply (spare_pays _ _ _).mpr
  change Pays _ (ContestQuery.run _ f.margin _ (openingBook w f held) _)
  rw [show (first::others).product labels = labels.map (fun l => (first,l)) ++ others.product labels from rfl,margins]
  exact marking_row first cs labels nd (others.product labels) (openingBook w f held) fresh _

end AzizMackenzie.WitnessCost

