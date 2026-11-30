import RelativeCore
namespace AzizMackenzie.WitnessPopulation
open Target SubCoreMachine Records
abbrev A (m : ℕ) := Fin (m+2)
def liftId {m} (i : Fin m) : A m := i.castSucc.castSucc
def old (m) : List (A m) := (List.finRange m).map liftId
def last (m) : A m := (Fin.last m).castSucc
def cutter (m) : A m := Fin.last (m+1)
def zero (m) : A m := 0
def top {m} (i : A m) : A m := if i.val < m then i else zero m
def weight {m} (i k : A m) : ℕ :=
  if i=cutter m then 1 else if k=top i then 3 else if k.val < m then 2 else 1

theorem old_mem {m} (i : A m) : i ∈ old m ↔ i.val < m := by
  simp only [old,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨j,rfl⟩; exact j.isLt
  · intro h; exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩

theorem inject {m} : Function.Injective (@liftId m) := fun _ _ h => Fin.ext (congrArg (fun x : A m => x.val) h)

theorem distinct (m) : (old m).Nodup := (List.nodup_finRange _).map inject

theorem order (m) : List.finRange (m+2) = old m ++ [last m,cutter m] := by
  rw [List.finRange_succ_last (n:=m+1),List.finRange_succ_last (n:=m)]
  simp [old,last,cutter,liftId,List.map_append,List.map_map,List.append_assoc,Function.comp_def]

theorem agents (m) : (rootRequest (cutter m)).agents = old m ++ [last m] := by
  simp only [rootRequest,order,List.filter_append,List.filter_cons]
  have held (i : A m) (hi : i ∈ old m) : (i != cutter m)=true := by
    have h := (old_mem i).mp hi
    apply bne_iff_ne.mpr
    intro eq; subst i; change m+1 < m at h; omega
  have diff : last m ≠ cutter m := fun e => by have := congrArg Fin.val e; simp [last,cutter] at this
  simp [List.filter_eq_self.mpr held,diff]

theorem old_head {m} (pos : 0 < m) : ∃ tail, old m = zero m::tail := by
  cases m with
  | zero => omega
  | succ m =>
    rw [old,List.finRange_succ,List.map_cons]
    exact ⟨_,rfl⟩

theorem zero_in {m} (h : 0 < m) : zero m ∈ old m := (old_mem _).mpr h

theorem unique_top {m} (i : A m) (noncut : i≠cutter m) (k : A m) (other : k≠top i) :
    weight i k < weight i (top i) := by
  simp only [weight,if_neg noncut,if_neg other,if_true]
  split <;> decide

theorem wt_top {m} (i : A m) (noncut : i≠cutter m) : weight i (top i)=3 := by simp [weight,noncut]

theorem low {m} (pos : 0 < m) (k : A m) (notheld : k∉old m) : weight (zero m) k=1 := by
  have zc : zero m≠cutter m := fun e => by have := congrArg Fin.val e; simp [zero,cutter] at this
  have kpos : ¬k.val < m := fun h => notheld ((old_mem _).mpr h)
  have neq : k≠zero m := fun e => notheld (e ▸ zero_in pos)
  simp [weight,zc,top,zero,pos,kpos] at *
  exact fun _ => neq

theorem high {m} (pos : 0 < m) (k : A m) (held : k∈old m) : 1<weight (zero m) k := by
  have zc : zero m≠cutter m := fun e => by have := congrArg Fin.val e; simp [zero,cutter] at this
  have h := (old_mem _).mp held
  simp only [weight,if_neg zc,if_pos h]
  split <;> decide

end AzizMackenzie.WitnessPopulation

