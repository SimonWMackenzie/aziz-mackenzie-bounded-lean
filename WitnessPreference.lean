import WitnessPopulation
import WitnessOpening
namespace AzizMackenzie.WitnessPopulation
open Target SubCoreMachine Records WitnessCost

variable {m : ℕ}
noncomputable def initialWorld (cs : A m → Physical.Cell (m+2)) : World (m+2) :=
  ⟨0,RootMeasured.initial (fun k => [cs k])⟩
def frame (m : ℕ) := rootRequest (cutter m)
def holds (m : ℕ) : List (Hand (m+2)) := (old m).reverse.map fun i => ⟨i,i,2*i.val⟩

private theorem whole (cs : A m → Physical.Cell (m+2)) (i k : A m) :
    (ofLex ((initialWorld cs).records.score i ((frame m).margin k))).1 = (cs k).cached i := by
  simp [initialWorld,frame,rootRequest,RootMeasured.initial,fromCache,Physical.amount] <;> rfl

theorem choice (cs : A m → Physical.Cell (m+2)) (w : ℝ) (pos : 0<w)
    (weights : ∀ i k, (cs k).cached i = (weight i k : ℝ)*w) (i : A m) (non : i≠cutter m) :
    favorite (initialWorld cs) i (frame m).margin (frame m).labels = some (top i) := by
  cases e : favorite (initialWorld cs) i (frame m).margin (frame m).labels with
  | none =>
    have none := (favorite_none _ _ _ _).mp e
    have mem : top i ∈ (frame m).labels := by simp [frame,rootRequest]
    simp [none] at mem
  | some k =>
    congr 1
    by_contra other
    have pref := (favorite_spec _ _ _ _ e).2 (top i) (by simp [frame,rootRequest])
    have strict : (initialWorld cs).records.score i ((frame m).margin k) <
        (initialWorld cs).records.score i ((frame m).margin (top i)) := by
      apply Prod.Lex.lt_iff.mpr; left
      rw [whole,whole,weights,weights]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast unique_top i non k other) pos
    exact (not_lt_of_ge pref) strict

theorem occupied_holds (k : A m) : occupied (holds m) k=true ↔ k∈old m := by
  rw [occupied_iff]; simp [holds,List.map_map,Function.comp_def]
theorem agent_holds (k : A m) : hasAgent (holds m) k=true ↔ k∈old m := by
  rw [holder_iff]; simp [holds,List.map_map,Function.comp_def]

theorem last_not (m) : last m∉old m := by rw [old_mem]; simp [last]
theorem cutter_not (m) : cutter m∉old m := by rw [old_mem]; simp [cutter]

theorem held_labels (m) : (frame m).labels.filter (occupied (holds m))=old m := by
  have a : (old m).filter (occupied (holds m)) = old m := List.filter_eq_self.mpr (fun x h => (occupied_holds x).mpr h)
  have h1 : occupied (holds m) (last m)=false := Bool.eq_false_iff.mpr (fun h => last_not _ ((occupied_holds _).mp h))
  have h2 : occupied (holds m) (cutter m)=false := Bool.eq_false_iff.mpr (fun h => cutter_not _ ((occupied_holds _).mp h))
  change (List.finRange (m+2)).filter _ = _
  rw [order,List.filter_append]
  simp [a,h1,h2]

theorem active (m) :
    (frame m).agents.filter (fun i => i==last m || hasAgent (holds m) i)=old m++[last m] := by
  change (rootRequest (cutter m)).agents.filter _ = _
  rw [agents,List.filter_eq_self]
  intro i hi
  rcases List.mem_append.mp hi with a|a
  · simp [(agent_holds i).mpr a]
  · simp only [List.mem_singleton] at a
    simp [a]

theorem initial_fresh (cs : A m → Physical.Cell (m+2)) (w : ℝ) (wp : 0<w) (pos : 0 < m)
    (weights : ∀ i k, (cs k).cached i = (weight i k : ℝ)*w) :
    ∀ k∈old m, Fresh (zero m) k cs (openingBook (initialWorld cs) (frame m) (holds m)) := by
  let W := initialWorld cs
  let f := frame m
  let M := owners W (holds m)
  let free := f.labels.filter (fun l => !occupied (holds m) l)
  have cmem : cutter m ∈ free := by
    apply List.mem_filter.mpr
    refine ⟨by simp [f,frame,rootRequest],?_⟩
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun h => cutter_not m ((occupied_holds _).mp h)
  obtain ⟨a,ha⟩ : ∃ a, favorite M (zero m) f.margin free=some a := by
    cases e : favorite M (zero m) f.margin free with
    | none => have empty := (favorite_none _ _ _ _).mp e; simp [empty] at cmem
    | some a => exact ⟨_,rfl⟩
  have af := (favorite_spec _ _ _ _ ha).1
  have notHeld : a∉old m := by
    intro member
    have old := (occupied_holds _).mpr member
    have freeA := (List.mem_filter.mp af).2
    simp [old] at freeA
  have primary : (ofLex (M.records.score (zero m) (f.margin a))).1 = w := by
    change (ofLex (W.records.score (zero m) (f.margin a))).1 = w
    rw [whole,weights,low pos a notHeld]; simp
  have oldZero : (ofLex (((f.benchmark (zero m)).read M.d))).1 = 0 := rfl
  have less : (f.benchmark (zero m)).read M.d < M.records.score (zero m) (f.margin a) :=
    Prod.Lex.lt_iff.mpr (Or.inl ((oldZero.trans_lt wp).trans_eq primary.symm))
  have target : (ofLex (stageTarget M f free (zero m))).1 = w := by
    simpa only [stageTarget,ha,max_eq_right less.le] using primary
  intro k hk
  constructor
  · rfl
  · change 2*k.val+1<2*(m+2)
    have := k.isLt; omega
  · exact whole cs (zero m) k
  · change (ofLex ((RootMeasured.initial (fun k => [cs k])).score (zero m) (2*k.val+1))).1 = 0
    simp [RootMeasured.initial,fromCache] <;> rfl
  · exact target.symm ▸ wp
  · change (ofLex (stageTarget M f free (zero m))).1 < _
    rw [target,weights]
    simpa using mul_lt_mul_of_pos_right (by exact_mod_cast high pos k hk : (1:ℝ)<(weight (zero m) k:ℝ)) wp

end AzizMackenzie.WitnessPopulation
