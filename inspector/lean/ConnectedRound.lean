import ConnectedSupply

namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks SubCoreMachine
variable {n b : ℕ}

noncomputable def retain (price : Fin n → ℝ) (s : Holdings n) (i : Fin n) (offers : Fin n → Table n) :
    Holdings n := fun j =>
  if j = i ∨ Connected.reserve (fun k a => amount k a) price s j < amount j (offers j)
    then some (offers j) else s j

theorem retain_ok {p : Profile n} {price s} (g : GoodState p price s) (i : Fin n) (missing : s i = none)
    {pieces} {offer : Fin n → Table n} (new : Returned p i pieces (price i) offer)
    (aside : ∀ j x, s j = some x → ∀ k, Disjoint (area x) (area (pieces k))) :
    GoodState p price (retain price s i offer) ∧
      ∀ j, Connected.Holds s j ∨ j = i → Connected.Holds (retain price s i offer) j := by
  let actual : Connected.Offer (fun j a => amount j a) price
      (fun a => TableValid (profileVal p) a ∧ a.length ≤ 1) area s i :=
    ⟨offer,missing,new.cutter,new.envy,fun j => ⟨new.valid j,new.one j⟩,new.separate,by
      intro j x hx k
      obtain ⟨l,sub⟩ := new.within k
      exact (aside j x hx l).mono_right sub⟩
  have same : retain price s i offer = Connected.update actual := by
    funext j
    by_cases take : j = i ∨ Connected.reserve (fun k a => amount k a) price s j < amount j (offer j) <;>
      simp [retain,Connected.update,actual,take]
  rw [same]
  exact ⟨Connected.update_good actual g,Connected.holds_update actual⟩

def subCost (n : ℕ) := passes n (n-1)*quota n
def drawCost (n : ℕ) := subCost n + (3*n)*(n+1)
def turnCost (n : ℕ) := drawCost n + n*n

noncomputable def round (price : Fin n → ℝ) (s : Holdings n) (i : Fin n) (bad : Program n b)
    (next : Holdings n → Program n b) : Program n (b+turnCost n) :=
  if (s i).isSome then spare (by omega) (next s)
  else
    let gs := gapList s
    if small : gs.length ≤ n then
      spare (by rw [readCost_eq]; unfold turnCost; have := Nat.mul_le_mul_right n small; omega)
        (gather (b:=b+drawCost n) gs fun xs =>
          if fits : portions i (price i) xs ≤ 3*n then
            spare (by rw [sliceCost_eq]; unfold drawCost; change b+subCost n+portions i (price i) xs*(n+1) ≤ _
                      have := Nat.mul_le_mul_right (n+1) fits; omega)
              (sliceAll (b:=b+subCost n) i (price i) xs fun batches => present i (CoreGridGeometry.labels (outputs batches))
                bad fun shares => next (retain price s i shares))
          else spare (by omega) bad)
    else spare (by omega) bad

theorem round_ok (p : Profile n) (two : 2 ≤ n) (price : Fin n → ℝ) (s : Holdings n) (i : Fin n)
    (positive : 0 < price i) (total : (profileVal p i).mass Target.start Target.finish = 3*n*price i)
    (good : GoodState p price s) (bad : Program n b) (next : Holdings n → Program n b)
    (post : ∀ u, GoodState p price u →
      (∀ j, Connected.Holds s j ∨ j=i → Connected.Holds u j) → Verified p (next u)) :
    Verified p (round price s i bad next) := by
  unfold round
  cases h : s i with
  | some q =>
    simp only [Option.isSome_some,Bool.true_eq,if_true]
    apply spare_ok
    exact post _ good (fun j m => m.elim id (fun e => e ▸ ⟨q,h⟩))
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,if_false]
    have small : (gapList s).length ≤ n := by
      rw [gapList,gapCount]
      simpa [occupiedIntervals] using available_space good i h
    rw [dif_pos small]
    apply spare_ok
    have track := inventory_sorted good
    apply gather_ok p _ (fun g hg => ((endpoints track).2 g hg).2.1)
    intro xs coords valid
    obtain ⟨many,fits⟩ := actual_count good i h positive total xs valid coords
    rw [dif_pos fits]
    apply spare_ok
    apply sliceAll_ok p i _ positive xs valid
    intro batch hs
    obtain ⟨among,old⟩ := gap_apart good coords
    have pool := makePool hs among
    have enough : n ≤ (outputs batch).length := pool.count ▸ many
    obtain ⟨off,contained⟩ := choosePool pool enough
    apply present_ok p two i _ (price i) off
    intro offer actual
    obtain ⟨state,kept⟩ := retain_ok good i h actual (by
      intro j x hx k
      obtain ⟨c,hc,sub⟩ := contained k
      exact (old j x hx c hc).mono_right sub)
    exact post _ state kept

end AzizMackenzie.ConnectedCuts

