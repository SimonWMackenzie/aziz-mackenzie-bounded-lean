import MainBranchProof

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks Set MeasureTheory

theorem actual_dispute {n N c b} (v : Profile n) (base : Bases N n) {B} (sc : Scales n N B)
    (core : Core n c) (auth : Honest v core) {W : Set ℝ} {sealed : State n}
    (x : Frame n) (good : Good v W x.toState) (history : Archive v sealed x)
    (avail : Finset (Fin (tokenCount N n))) (log : Unused base (fraction n B) avail x.remaining)
    (clean : ∀ j ∈ familyJobs base, Clear (fraction n B) (fun i => amount i x.remaining) j)
    {pr j pre cand post tail} (path : PassPath v (fraction n B) (familyJobs base) [] x.remaining
      (.dispute pr j pre cand post tail))
    (next : Frame n → Program n b)
    (complete : ∀ z, (∃ i, amount i cand.table < fraction n B*amount i z.remaining) →
      Acceptable v W sealed base (fraction n B) (.separated z cand.table) → Verified v (next z))
    (again : ∀ z, (¬ ∃ i, amount i cand.table < fraction n B*amount i z.remaining) →
      ∀ updated : Finset (Fin (tokenCount N n)), updated.card < avail.card →
      Good v W (z.replace (reunite cand.table z.remaining)).toState →
      Archive v sealed (z.replace (reunite cand.table z.remaining)) →
      Unused base (fraction n B) updated (reunite cand.table z.remaining) → Verified v (next z)) :
    Verified v (doDispute core B cand.table (x.replace (returnedTable pr pre post tail)) next) := by
  classical
  let f := fraction n B
  let E := cand.table
  let R := returnedTable pr pre post tail
  let start := x.replace R
  obtain ⟨ce,cr,sep,cover⟩ := disputed_tables v path ⟨good.rest.valid,good.rest.ordered⟩
  have e : MeasuredExits.Checked v E := ⟨ce.1,ce.2⟩
  have r : MeasuredExits.Checked v R := ⟨cr.1,cr.2⟩
  have ipos : (0:ℝ)<n := by exact_mod_cast (by have := sc.agents; omega : 0<n)
  have fpos := sc.positive
  have fsmall := sc.small
  have hf1 : f≤1 := by change fraction n B ≤ 1; linarith
  let V := bank x.toState ∪ area R
  obtain ⟨started,held⟩ := pause v x good r sep cover
  obtain ⟨snap,owner,rfl,w⟩ := family_dispute sc.positive.le base x.remaining good.rest path
  have ar : Archive v sealed start := history.replace _
  have firstSum (i : Fin n) := values_split v e r good.rest sep cover i
  unfold doDispute
  apply embedBudget_ok
  apply dispute_ok (by have := sc.agents; omega) v core auth B E sc.contraction start started
  intro mid z step state stop smaller remainTrace
  have archMid := Archive.steps step ar started
  have goodMid : Good v V mid.toState := step.good started
  have arch := archMid.follows goodMid remainTrace
  have finalSmall (i : Fin n) : amount i z.remaining ≤ amount i R :=
    (smaller i).trans (step.mono i)
  have reduced (i : Fin n) : amount i z.remaining ≤ f * amount i x.remaining := by
    have a := step.all_shrink (by have := sc.agents; omega) B i
    have initLe : amount i R ≤ amount i x.remaining := by
      linarith [firstSum i,nonnegative_remaining v i E e]
    exact (smaller i).trans (a.trans (mul_le_mul_of_nonneg_left initLe sc.positive.le))
  obtain ⟨i,sig⟩ := witness_ratio (by have := sc.agents; omega) sc.positive.le sc.reserved
    (fun i => nonnegative_remaining v i x.remaining good.rest) w reduced
  by_cases mixed : ∃ a, amount a E < f*amount a z.remaining
  · obtain ⟨a,outside⟩ := mixed
    have nn : (2:ℝ)<n := by exact_mod_cast sc.agents
    have fn : f ≤ (n:ℝ) := by linarith
    have low : amount a E < (n:ℝ)*amount a z.remaining := outside.trans_le
      (mul_le_mul_of_nonneg_right fn
        (nonnegative_remaining v a _ state.rest))
    apply complete z ⟨a,outside⟩
    exact .separated arch e V state held stop
      (discrepancy_populations (by have := sc.agents; omega) E _ stop i a sig low)
  · let a := cand.marker.agent
    let t := code (snap,owner,a) w.nonowner.symm
    have eq : label t = (snap,owner,a) := label_code _ _
    have clear := clean _ (familyJob_mem base snap owner)
    have fresh : t ∈ avail := log.fresh base snap owner a w.nonowner w.requested
      (nonnegative_remaining v a _ good.rest) clear
    obtain ⟨apart,_,_⟩ := held.parts z state
    have eqS (i : Fin n) := reunite_value v e state.rest apart i
    have less (i : Fin n) : amount i (reunite E z.remaining) ≤ amount i x.remaining := by
      rw [eqS]; linarith [firstSum i,finalSmall i]
    have bonusNN := (clear a).1
    have noSmall : f*amount a z.remaining ≤ amount a E := le_of_not_gt (fun bad => mixed ⟨a,bad⟩)
    have fTiny : f*(1+f)<1 := by
      have p : 0<f := fpos
      have q : f<1/2 := fsmall
      nlinarith [mul_nonneg p.le (show 0≤1/2-f by linarith)]
    have sumNN := add_nonneg (nonnegative_remaining v a z.remaining state.rest) (nonnegative_remaining v a E e)
    have saved := Locked.restored fpos fTiny hf1 sumNN noSmall w.covers bonusNN
    apply again z mixed (avail.erase t) (by rw [Finset.card_erase_of_mem fresh]; have := Finset.card_pos.mpr ⟨_,fresh⟩; omega)
      (held.close e z state) (arch.replace _)
    apply log.record less t
    rw [eq]
    change Locked f ((familyJob base snap owner).bonus a) (amount a (reunite E z.remaining))
    rw [eqS,add_comm]
    exact saved

end AzizMackenzie.MainSchedule