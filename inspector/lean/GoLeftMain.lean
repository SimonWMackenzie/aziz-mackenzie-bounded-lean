import GoLeftTrace
import MainInactive
import MainCutterMemory
import MainFinalSweep

namespace AzizMackenzie.MainSchedule
open Target Physical ResidueLift MeasuredExits ExtractionMarks Main GoLeftPhysical GoLeftControl Set MeasureTheory
open MainBounds PoolTables
variable {n : ℕ}

noncomputable def cashOut {J : Type*} (original : Table n) (names : Fin n → List (Fin n)) (k : Fin n)
    (out : Ledger J n) : AfterGoLeft n :=
  ⟨out.assigned,recover original out.unassigned,exitGroup names k⟩

theorem cashOut_ok {J : Type*} (p : Profile n) (original start : Table n)
    (validated : TableValid (PhysicalTarget.profileVal p) original)
    (disjoint : original.Pairwise (fun a b => Disjoint (cellArea a) (cellArea b)))
    (same : area original = area start) (ch : MeasuredExits.Checked p start)
    (names : Fin n → List (Fin n)) (k : Fin n) (out : Ledger J n) {f : ℝ} {U : Set ℝ}
    (settled : Settled p U (fun i => amount i start) f names k out)
    (anchored : Anchored original out.unassigned) :
    AfterGoLeftOK p U start f (cashOut original names k out) := by
  let answer := cashOut original names k out
  obtain ⟨valid,sorted⟩ := recover_sound p original out.unassigned validated disjoint
  have rest : area answer.remaining = area out.unassigned := recover_geometry _ _ anchored
  have bankEq : answer.bank = U \ area out.unassigned := settled.division.covers
  refine ⟨⟨valid,sorted⟩,bankEq.symm ▸ settled.division,settled.fair,?_,?_,?_,settled.smallGroup,?_,settled.margin⟩
  · change Disjoint answer.bank (area answer.remaining)
    rw [bankEq,rest]
    exact disjoint_sdiff_left
  · change answer.bank ∪ area answer.remaining = U
    rw [bankEq,rest]
    exact diff_union_of_subset settled.free
  · exact Finset.card_pos.mpr ⟨k,Finset.mem_insert_self _ _⟩
  · intro i
    letI := p.finite i
    change amount i (recover original out.unassigned) ≤ amount i start
    rw [value_area p i _ valid sorted,value_area p i _ ch.valid ch.ordered,
      recover_geometry _ _ anchored,←same]
    exact measureReal_mono (anchored_subset anchored)

noncomputable def actualHandler (n : ℕ) (q : ℕ) (child : Lower n q) :
    SuccessHandler n (snapshots n) (0 + ExtractionMarks.copies n*q) where
  run base frame rows tail next := embedBudget (by simp) (execute base rows tail child fun work names k out =>
      next (addParked base frame work (cashOut (foundation rows tail).flatten names k out)))

theorem actualHandler_ok {q : ℕ} (hn : 5≤n) (child : Lower n q) (ok : LowerCorrect child) :
    (actualHandler n q child).Correct (batches n) (by omega) := by
  intro b p input checked base sealed x rows tail gen first now archive pos clear path next finish
  let f := fraction n (batches n)
  let u := fun i => amount i x.remaining
  have params := printed_scales hn
  have com := finished_jobs path rows tail rfl
  change rows.map AssignedStrips.job = familyJobs base at com
  have cust := path.custody (area x.remaining) now.rest.valid (initial_custody _)
  have facts := finished_facts pos params.positive params.small params.reserved path clear (by simp)
    now.rest.valid now.rest.ordered (startAccount _ _) (by simp [familyJobs_length]) rows tail rfl
  have sound := families_sound path (by simp) rows tail rfl
  have bf := archive_facts gen first archive now
  have gross (j : Fin (snapshots n)) : ∃ k, ((familyOrders rows j) k).length<n-1 := by
    let name : Unit ↪ Fin (snapshots n) := ⟨fun _ => j,fun _ _ _ => Subsingleton.elim _ _⟩
    have ordered (a : Unit) (k : Fin n) : bundleAgents (recorded (name a).val k rows) = familyOrders rows j k := rfl
    obtain ⟨c,a,old,ne,le,equal,total⟩ := (current_whole_rows gen checked first archive now j).witnesses
    have val := value_area p c _ now.rest.valid now.rest.ordered
    have below := actual_demand params.positive.le path (area x.remaining) subset_rfl now.rest.valid now.rest.ordered
      (by simp) rows tail rfl
    have asks : ∀ r ∈ rows, Below f u r := by
      intro r hr i hi
      rw [show u i = _ from value_area p i _ now.rest.valid now.rest.ordered]
      exact below r hr i hi
    exact selection_deficient name () (familyOrders rows j) base ordered com asks
      (fun k => (facts _ (lookup_family base rows com j k)).no_owner)
      (fun k => (facts _ (lookup_family base rows com j k)).unique) (by omega)
      c a ne old (pos c) (val.le.trans le) equal total (parameter_scale hn)
  unfold actualHandler
  apply embedBudget_ok (by simp)
  apply execute_ok p base rows tail x.remaining u f com bf facts sound cust (enough_common hn base path)
    gross (fun i => (pos i).le) params.positive.le (significant_margin hn) child ok
  intro work names k out active anchored
  apply finish
  apply addParked_ok p (parked_ok input base sealed x work gen first archive now)
  obtain ⟨valid,apart⟩ := supplied_foundation p path ⟨now.rest.valid,now.rest.ordered⟩
  exact cashOut_ok p _ _ valid apart (foundation_area _ cust) now.rest names k out active anchored

end AzizMackenzie.MainSchedule


