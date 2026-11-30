import WitnessQueryCost

/-! The concrete contest's first agent marking a list of previously untouched
single-interval labels. Strict primary comparisons make the accounting
independent of all infinitesimal refinements and of all subsequent answers. -/
namespace AzizMackenzie.WitnessCost
open Target Records Records.ContestBatch
variable {n b : ℕ}
abbrev Book (n : ℕ) := SubCoreMachine.Book n

structure Fresh (i k : Fin n) (cells : Fin n → Physical.Cell n) (w : Book n) : Prop where
  chain : w.state.chain k = [2*k.val,2*k.val+1]
  named : 2*k.val+1 < w.state.next
  whole : (ofLex (w.state.score i (2*k.val))).1 = (cells k).cached i
  empty : (ofLex (w.state.score i (2*k.val+1))).1 = 0
  positive : 0 < (ofLex (w.target i)).1
  strict : (ofLex (w.target i)).1 < (cells k).cached i

private noncomputable def update (w : Book n) (i k : Fin n) (x : ℝ) (observed : Fin n → ℝ) : Book n :=
  let t := trimLift w.state k i (w.target i)
  let hi := 2*k.val
  let lo := hi+1
  putMark w (i,k) (insert t k [] hi lo [] x
    (Trimming.insertScores i (fun j => t.score j lo) (fun j => t.score j hi) observed (liftValue (w.target i) 0)))

private theorem untouched (i k l : Fin n) (cs : Fin n → Physical.Cell n) (w : Book n)
    (fresh : Fresh i l cs w) (other : l≠k) (x val) : Fresh i l cs (update w i k x val) := by
  have lo := fresh.named
  have hi : 2*l.val < w.state.next := by omega
  constructor
  · change (insert _ k [] _ _ [] _ _).chain l = _
    rw [insert_chain_else other]
    exact fresh.chain
  · change 2*l.val+1 < w.state.next+1
    omega
  · change (ofLex ((insert _ k [] _ _ [] _ _).score i (2*l.val))).1 = _
    simpa only [Records.insert,trimLift,State.refine,if_neg hi.ne,lift_real] using fresh.whole
  · change (ofLex ((insert _ k [] _ _ [] _ _).score i (2*l.val+1))).1 = _
    simpa only [Records.insert,trimLift,State.refine,if_neg lo.ne,lift_real] using fresh.empty
  · exact fresh.positive
  · exact fresh.strict

private theorem one (i k : Fin n) (cs : Fin n → Physical.Cell n) (w : Book n)
    (h : Fresh i k cs w) (q : ℕ) (next : Book n → Program n b)
    (later : ∀ x val, Pays q (next (update w i k x val))) :
    Pays (q+(n+1)) (ContestQuery.step (fun l => [cs l]) (fun l => 2*l.val) (i,k) w next) := by
  let t := trimLift w.state k i (w.target i)
  have above : w.target i < w.state.score i (2*k.val) := Prod.Lex.lt_iff.mpr (Or.inl (h.strict.trans_eq h.whole.symm))
  have below : t.score i (2*k.val+1) < liftValue (w.target i) 0 :=
    Prod.Lex.lt_iff.mpr (Or.inl (h.empty.trans_lt h.positive))
  have high : (ofLex (t.score i (2*k.val))).1 ≠ (ofLex (liftValue (w.target i) 0)).1 :=
    (h.strict.trans_eq h.whole.symm).ne'
  have low : (ofLex (t.score i (2*k.val+1))).1 ≠ (ofLex (liftValue (w.target i) 0)).1 :=
    (h.empty.trans_lt h.positive).ne
  simp only [ContestQuery.step,if_pos above.le,h.chain,seekMargin,if_true,RecordQuery.run,RecordTree.markTree]
  dsimp only [t] at below high low
  simp only [GapScan.locate,if_pos below,if_neg high,if_neg low]
  exact strict_suffix i (cs k) _ h.positive h.strict q _ later

/-- No cut or evaluation hidden in later marks is needed for this
lower bound. Each of the selected calls consumes one Cut and n Evals. -/
theorem marking_row (i : Fin n) (cs : Fin n → Physical.Cell n) (ls : List (Fin n))
    (distinct : ls.Nodup) (tail : List (Fin n × Fin n)) (w : Book n)
    (fresh : ∀ k ∈ ls, Fresh i k cs w) (next : Book n → Program n b) :
    Pays (ls.length*(n+1))
      (ContestQuery.run (fun l => [cs l]) (fun l => 2*l.val)
        (ls.map (fun k => (i,k)) ++ tail) w next) := by
  induction ls generalizing w with
  | nil => simp [Pays]
  | cons k ks ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp distinct
    rw [List.length_cons,Nat.succ_mul]
    simp only [List.map_cons,List.cons_append,ContestQuery.run]
    apply one i k cs w (fresh k List.mem_cons_self)
    intro x val
    apply ih nd
    intro l hl
    exact untouched i k l cs w (fresh _ (List.mem_cons_of_mem _ hl)) (fun e => off (e ▸ hl)) _ _

end AzizMackenzie.WitnessCost

