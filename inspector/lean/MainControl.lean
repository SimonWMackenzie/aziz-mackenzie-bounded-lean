import MainGap
import MainHeld
import ExtractionRestoreSound

namespace AzizMackenzie.MainSchedule
open Target Physical ExtractionMarks MeasuredExits

inductive Branch (n : ℕ) where
  | dominant (frame : Frame n) (agents : Finset (Fin n))
  | separated (frame : Frame n) (disputed : Table n)
  | ready (frame : Frame n) (families : List (AssignedStrips n)) (tail : Table n)
  | exhausted

def disputeHeight (n c B b : ℕ) := height c (height (B*c) b n) (n*B)
def passHeight (n N c B b : ℕ) := passBudget n (disputeHeight n c B b) (N*n)
def iterationHeight (n N c B b : ℕ) := height c (passHeight n N c B b) (gapLimit N n B)
def prepareHeight (n N c B b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => iterationHeight n N c B (prepareHeight n N c B b k)

theorem dispute_room (n c B b : ℕ) : b ≤ disputeHeight n c B b := by
  simp only [disputeHeight,height_eq]; omega
theorem pass_room (n N c B b : ℕ) : b ≤ passHeight n N c B b := by
  exact (dispute_room _ _ _ _).trans (reserveForRest _ _ _)
theorem prepare_room (n N c B b k : ℕ) : b ≤ prepareHeight n N c B b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply (ih.trans (pass_room n N c B _)).trans
    simp only [prepareHeight,iterationHeight,height_eq]; omega

noncomputable def doDispute {n c b} (core : Core n c) (B : ℕ) (E : Table n) (x : Frame n)
    (next : Frame n → Program n b) : Program n (disputeHeight n c B b) :=
  embedBudget (by rw [disputeHeight,repeated_length]) (dispute core B E x next)

noncomputable def doPass {n N b} (base : Bases N n) (f : ℝ) (x : Frame n)
    (next : PassResult n → Program n b) : Program n (passBudget n b (N*n)) :=
  embedBudget (by rw [familyJobs_length]) (attempt f next (familyJobs base) [] x.remaining)

/-- A failed dispute discards every provisional extraction. The recursive call
re-enters the initial bonus-gap and domination tests on the restored cake. -/
noncomputable def prepare {n N c b} (core : Core n c) (base : Bases N n) (B : ℕ)
    (next : Branch n → Program n b) : (fuel : ℕ) → Frame n → Program n (prepareHeight n N c B b fuel)
  | 0, _ => next .exhausted
  | k+1, x =>
    let f := (1-2/(n:ℝ))^B
    let remaining := prepareHeight n N c B b k
    gapLoop core base f (fun y =>
      match domPick y.toState with
      | some group => embedBudget ((prepare_room n N c B b k).trans (pass_room n N c B remaining))
          (next (.dominant y group))
      | none => doPass base f y fun
        | .success rows tail => embedBudget ((prepare_room n N c B b k).trans (dispute_room n c B remaining))
            (next (.ready y rows tail))
        | .dispute saved _ before cand after tail =>
          doDispute core B cand.table (y.replace (returnedTable saved before after tail)) fun z =>
            if ∃ i, amount i cand.table < f*amount i z.remaining then
              embedBudget (prepare_room n N c B b k) (next (.separated z cand.table))
            else prepare core base B next k (z.replace (reunite cand.table z.remaining)))
      (gapLimit N n B) x

noncomputable def drive {n c b} (core : Core n c) (hn : 0<n) (N B : ℕ) (input : Table n)
    (next : Bases N n → Branch n → Program n b) :=
  generate core hn 0 (start input) N fun base state =>
    prepare core base B (next base) (N*n*(n-1)+1) (Frame.seal state)

end AzizMackenzie.MainSchedule