import OperationalCost
namespace AzizMackenzie.OperationalCost
open Target Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks SubCoreMachine
open ConnectedCuts QueryPost ConnectedLengths Set MeasureTheory
variable {n b : ℕ}

def budgetDraw (n F : ℕ) := F+3*n*(n+1)
def budgetTurn (n F : ℕ) := budgetDraw n F+n*n

noncomputable def offer (F : ℕ) (i : Fin n) (t : Fin n → Table n) (bad : Program n b)
    (next : (Fin n → Table n) → Program n b) : Program n (b+F) :=
  fitted F i t (fun _ => bad) (fun r => match decode i t r with
    | none => bad | some out => next out.assigned)

theorem offer_ok (Q : Terminal) (p : Profile n) (two : 2 ≤ n) {F} (lim : Actual n F)
    (i : Fin n) (t : Fin n → Table n) (price : ℝ) (off : Supplied p i t price)
    (bad : Program n b) (next : (Fin n → Table n) → Program n b)
    (post : ∀ z, Returned p i t price z → Accepts Q p (next z)) :
    Accepts Q p (offer F i t bad next) := by
  apply fitted_ok Q p two lim i t off.valid (fun k => order_of_one _ (off.one k)) ⟨off.separate,price,off.equal⟩
  intro r h
  obtain ⟨z,found,good⟩ := decoded_supplied p i t price off r h
  change Accepts Q p (match decode i t r with | none => bad | some out => next out.assigned)
  rw [found]
  exact post _ good

noncomputable def budgetRound (F : ℕ) (price : Fin n → ℝ) (s : Holdings n) (i : Fin n) (bad : Program n b)
    (next : Holdings n → Program n b) : Program n (b+budgetTurn n F) :=
  if (s i).isSome then spare (by omega) (next s)
  else
    let gs := gapList s
    if small : gs.length ≤ n then
      spare (by rw [readCost_eq]; unfold budgetTurn; have := Nat.mul_le_mul_right n small; omega)
        (gather (b:=b+budgetDraw n F) gs fun xs =>
          if fits : portions i (price i) xs ≤ 3*n then
            spare (by rw [sliceCost_eq]; unfold budgetDraw; change b+F+portions i (price i) xs*(n+1) ≤ _
                      have := Nat.mul_le_mul_right (n+1) fits; omega)
              (sliceAll (b:=b+F) i (price i) xs fun batches => offer F i (CoreGridGeometry.labels (outputs batches))
                bad fun shares => next (retain price s i shares))
          else spare (by omega) bad)
    else spare (by omega) bad

theorem budgetRound_ok (Q : Terminal) (p : Profile n) (two : 2 ≤ n) {F} (lim : Actual n F) (price : Fin n → ℝ) (s : Holdings n) (i : Fin n)
    (positive : 0 < price i) (total : (profileVal p i).mass Target.start Target.finish = 3*n*price i)
    (good : GoodState p price s) (bad : Program n b) (next : Holdings n → Program n b)
    (post : ∀ u, GoodState p price u →
      (∀ j, Connected.Holds s j ∨ j=i → Connected.Holds u j) → Accepts Q p (next u)) :
    Accepts Q p (budgetRound F price s i bad next) := by
  unfold budgetRound
  cases h : s i with
  | some q =>
    simp only [Option.isSome_some,Bool.true_eq,if_true]
    apply Rules.AzizMackenzie.SubCoreMachine.spare_ok Q
    exact post _ good (fun j m => m.elim id (fun e => e ▸ ⟨q,h⟩))
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,if_false]
    have small : (gapList s).length ≤ n := by
      rw [gapList,gapCount]
      simpa [occupiedIntervals] using available_space good i h
    rw [dif_pos small]
    apply Rules.AzizMackenzie.SubCoreMachine.spare_ok Q
    have track := inventory_sorted good
    apply Rules.AzizMackenzie.ConnectedCuts.gather_ok Q p _ (fun g hg => ((endpoints track).2 g hg).2.1)
    intro xs coords valid
    obtain ⟨many,fits⟩ := actual_count good i h positive total xs valid coords
    rw [dif_pos fits]
    apply Rules.AzizMackenzie.SubCoreMachine.spare_ok Q
    apply Rules.AzizMackenzie.ConnectedCuts.sliceAll_ok Q p i _ positive xs valid
    intro batch hs
    obtain ⟨among,old⟩ := gap_apart good coords
    have pool := makePool hs among
    have enough : n ≤ (outputs batch).length := pool.count ▸ many
    obtain ⟨off,contained⟩ := choosePool pool enough
    apply offer_ok Q p two lim i _ (price i) off
    intro offer actual
    obtain ⟨state,kept⟩ := retain_ok good i h actual (by
      intro j x hx k
      obtain ⟨c,hc,sub⟩ := contained k
      exact (old j x hx c hc).mono_right sub)
    exact post _ state kept


def budgetLoop (n F b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => budgetLoop n F b k + budgetTurn n F

theorem budgetLoop_eq (n F b k : ℕ) : budgetLoop n F b k = b+k*budgetTurn n F := by
  induction k with
  | zero => simp [budgetLoop]
  | succ k ih => simp only [budgetLoop,ih,Nat.succ_mul,Nat.add_assoc]

noncomputable def budgetVisit (F : ℕ) (price : Fin n → ℝ) (next : Holdings n → Program n b) :
    (agents : List (Fin n)) → Holdings n → Program n (budgetLoop n F b agents.length)
  | [],s => next s
  | i::is,s => budgetRound F price s i (.done (fun _ => [])) (budgetVisit F price next is)

theorem budgetVisit_ok (Q : Terminal) (p : Profile n) (two : 2 ≤ n) {F} (lim : Actual n F) (price : Fin n → ℝ)
    (pos : ∀ i, 0<price i)
    (total : ∀ i, (profileVal p i).mass Target.start Target.finish = 3*n*price i)
    (agents : List (Fin n)) (s : Holdings n) (g : GoodState p price s)
    (next : Holdings n → Program n b)
    (post : ∀ u, GoodState p price u →
      (∀ j, Connected.Holds s j ∨ j∈agents → Connected.Holds u j) → Accepts Q p (next u)) :
    Accepts Q p (budgetVisit F price next agents s) := by
  induction agents generalizing s with
  | nil => exact post _ g (fun j hj => hj.resolve_right (by simp))
  | cons i ls ih =>
    apply budgetRound_ok Q p two lim price s i (pos _) (total _) g
    intro u good hold
    apply ih u good
    intro z finished remained
    apply post z finished
    intro j h
    rcases h with was | current
    · exact remained j (.inl (hold j (.inl was)))
    · rcases List.mem_cons.mp current with e|part
      · exact remained j (.inl (hold j (.inr e)))
      · exact remained j (.inr part)


noncomputable def budgetTotals (F : ℕ) (totals : Fin n → ℝ) : Program n (budgetLoop n F 0 (List.finRange n).length) :=
  simulate (flags totals) (budgetVisit F (threshold totals) (fun s => .done (physicalOutput s)) (List.finRange n) (fun _ => none))

private def terminal (p : Profile n) : Terminal := fun m result => ∀ h : m=n, PartialResult p (h ▸ result)

theorem budgetTotals_ok (p : Profile n) (two : 2 ≤ n) {F} (lim : Actual n F) (totals : Fin n → ℝ)
    (measured : ∀ i, totals i = (p.μ i).real Target.cake) : Accepts (terminal p) p (budgetTotals F totals) := by
  let v := mixed p (flags totals)
  obtain ⟨pos,total,cash⟩ := effective p two totals measured
  apply simulate_ok
  apply budgetVisit_ok (terminal p) v two lim (threshold totals) pos total
  · constructor <;> simp
  · intro s good all
    change ∀ h : n=n, PartialResult p (h ▸ physicalOutput s)
    intro h
    exact physical_of_effective totals measured (output_good good cash pos (fun j => all j (.inr (by simp))))


noncomputable def connected (n F : ℕ) : Program n (budgetLoop n F 0 (List.finRange n).length+n) :=
  CompileTrim.readVector Target.start Target.finish n id (budgetTotals F)

theorem connected_charge (p : Profile n) (two : 2≤n) {F} (lim : Actual n F) :
    (∃ q a, Runs p (connected n F) q a) ∧ ∀ q a, Runs p (connected n F) q a →
      q ≤ n*(F+n*n+3*n*(n+1)+1) ∧ PartialResult p a := by
  have correct : Accepts (terminal p) p (connected n F) := by
    apply Rules.AzizMackenzie.CompileTrim.readVector_ok (terminal p) p _ _ (by norm_num [Target.start,Target.finish])
    exact budgetTotals_ok p two lim _ (fun _ => rfl)
  refine ⟨QueryPost.exists_run correct,?_⟩
  intro q a r
  obtain ⟨used,g⟩ := QueryPost.runs r correct
  simp only [List.length_finRange,budgetLoop_eq,zero_add,budgetTurn,budgetDraw] at used
  exact ⟨by nlinarith,g rfl⟩

end AzizMackenzie.OperationalCost
