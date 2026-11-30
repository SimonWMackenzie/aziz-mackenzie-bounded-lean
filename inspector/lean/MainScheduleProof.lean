import MainRestart
import MainCoreChecked

namespace AzizMackenzie.MainSchedule
open Target Physical ExtractionMarks MeasuredExits Set MeasureTheory

theorem prepare_ok {n N c b} (v : Profile n) (core : Core n c) (auth : Honest v core)
    (base : Bases N n) {B} (sc : Scales n N B)
    (nonneg : ∀ j k i, 0 ≤ (familyJob base j k).bonus i)
    (next : Branch n → Program n b) {W sealed}
    (finish : ∀ result, Acceptable v W sealed base (fraction n B) result → Verified v (next result)) :
    ∀ fuel x, Good v W x.toState → Archive v sealed x →
      ∀ avail : Finset (Fin (tokenCount N n)), avail.card < fuel →
        Unused base (fraction n B) avail x.remaining → Verified v (prepare core base B next fuel x) := by
  intro fuel
  induction fuel with
  | zero => intro x good archive avail impossible; omega
  | succ k ih =>
    intro x good archive avail cap locked
    rw [prepare]
    apply clear_gaps_ok sc.agents sc.snapshots v core auth base B sc.batches x good
    intro y ok quiet mono steps
    have archived := archive.follows good steps
    have free := locked.smaller mono
    cases hit : domPick y.toState with
    | some D =>
      obtain ⟨inh,short,test⟩ := picked_dom hit
      exact embedBudget_ok _ (finish _ (.dominant ok archived inh short test))
    | none =>
      have pos := strict_at_extraction (by have := sc.agents; omega) v y.toState ok hit
      have clear := no_gap quiet nonneg (fun i => (pos i).le)
      unfold doPass
      apply embedBudget_ok
      apply attempt_ok v _ sc.positive sc.small _ pos (N*n*(n-1)) sc.reserved _ clear [] _
        ok.rest.valid ok.rest.ordered 0 (startAccount _ _) (by rw [familyJobs_length]; simp)
      intro out path
      cases out with
      | success rows tail => exact embedBudget_ok _ (finish _ (.ready ok archived pos clear path))
      | dispute saved j before cand after tail =>
        apply actual_dispute v base sc core auth y ok archived avail free clear path
        · intro z cut result
          simp only [fraction] at cut
          rw [if_pos cut]
          exact embedBudget_ok _ (finish _ result)
        · intro z nocut updated fewer newer paid logs
          simp only [fraction] at nocut
          rw [if_neg nocut]
          exact ih _ newer paid updated (by omega) logs

theorem Generated.nonnegative {n} {v : Profile n} {hn first s k base after}
    (h : Generated v hn first s k base after) :
    ∀ j l i, 0 ≤ (familyJob base j l).bonus i := by
  induction h with
  | nil => exact fun j => j.elim0
  | step call rest ih =>
    intro j
    refine Fin.cases ?_ (fun a => ?_) j
    · intro k i
      exact sub_nonneg.mpr (call.envy i k)
    · exact ih a

/-- From a checked physical input, the actual bounded Core tree generates all
snapshots and runs the finite restart loop. Exhaustion cannot be returned. -/
theorem drive_ok {n b} (v : Profile n) (h : 5≤n) (input : Table n) (chk : MeasuredExits.Checked v input)
    (next : Bases (MainBounds.snapshots n) n → Branch n → Program n b)
    (post : ∀ base result sealed, Generated v (by omega) 0 (start input) _ base sealed →
      Good v (area input) sealed →
      Acceptable v (area input) sealed base (fraction n (MainBounds.batches n)) result →
      Verified v (next base result)) :
    Verified v (drive (protocolCore (by omega)) (by omega) (MainBounds.snapshots n) (MainBounds.batches n) input next) := by
  let N := MainBounds.snapshots n
  let B := MainBounds.batches n
  let core := protocolCore (n:=n) (by omega)
  have auth : Honest v core := protocolCore_ok _ _
  unfold drive
  apply generate_ok v core auth _ _ _ (start_ok _ _ chk)
  intro base sealed generated good
  apply prepare_ok v core auth base (printed_scales h) generated.nonnegative _ (fun result => post base result _ generated good)
    _ _ good Archive.initial Finset.univ
  · rw [Finset.card_univ,Fintype.card_fin,number_labels]; omega
  · intro k no; exact (no (Finset.mem_univ _)).elim

end AzizMackenzie.MainSchedule