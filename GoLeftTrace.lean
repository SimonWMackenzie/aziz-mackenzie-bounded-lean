import GoLeftDriver
import GoLeftLedgerInventory
import GoLeftTerminal
import ExtractionDemand
namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget IntervalLists SuffixCut GoLeftControl GoLeftPhysical Set MeasureTheory
variable {n N q b : ℕ}

theorem execute_ok (p : Profile n) (base : Bases N n) (rows : List (AssignedStrips n))
    (tail start : Table n) (u : Fin n → ℝ) (f : ℝ)
    (complete : rows.map AssignedStrips.job = familyJobs base)
    (bf : BaseFacts p base (area start)) (facts : ∀ r ∈ rows, RowFacts p f u r)
    (sound : ∀ r ∈ rows, SoundFamily p r) (cust : Custody (area start) (booked rows ++ [area tail]))
    (stock : ∃ pool : Finset (Fin N), pool.card = Capacity n ∧ Common rows pool)
    (short : ∀ j : Fin N, ∃ k, ((familyOrders rows j) k).length < n-1)
    (nonneg : ∀ i, 0 ≤ u i) (nf : 0 ≤ f) (scale : f^2 ≤ Real.sqrt f - n*f)
    (child : ∀ m, 0 < m → m < n → Program m q) (valid : ∀ m hm lt v, Verified v (child m hm lt))
    (next : (work : Finset (Fin N)) → (Fin n → List (Fin n)) → Fin n → Ledger (↥work) n → Program n b)
    (post : ∀ work names k out, Settled p (area start ∪ activeBases base work) u f names k out →
      Anchored (foundation rows tail).flatten out.unassigned → Verified p (next work names k out)) :
    Verified p (execute base rows tail child next) := by
  classical
  let work := working N rows
  have chosen := working_spec stock
  let one : ↥work := ⟨work.min' (working_nonempty chosen.1),Finset.min'_mem _ _⟩
  let sel := selectedRows rows work one chosen.2
  let s := sel.snap base bf complete facts cust one
  have insufficient : ∃ k, (s.extractors k).length < n-1 := short one.val
  have ready : Ready sel.order := ⟨s.no_owner,s.distinct,insufficient⟩
  have sep := sel.separated base bf complete facts cust one
  have corr := sel.corresponds base bf complete facts cust one sound
  have slack : (n:ℝ)*f ≤ Real.sqrt f := by linarith [sq_nonneg f]
  let meas := sel.measured base bf complete facts cust one sound (fun i => mul_nonneg nf (nonneg i)) slack nonneg
  let orig := (foundation rows tail).flatten
  let t := sel.tables base
  let U := area start ∪ activeBases base work
  let extra := fun (old : Ledger (↥work) n) d =>
    Inventory s U (area old.unassigned) (old.view d) ∧ Anchored orig old.unassigned
  have strips (j k g) : Anchored orig (t.strip j k g) := strip_anchor sel base complete j k g
  have reg (i : Fin n) (j : ↥work) (k : Fin n) (ne : i ≠ k) (absent : i ∉ s.extractors k) :
      Real.sqrt f*u i ≤ (p.μ i).real (s.base j i) - (p.μ i).real (s.base j k) := by
    change i ∉ sel.order k at absent
    rw [←sel.same j k] at absent
    have a := (facts _ (sel.row_mem base complete j k)).large i ne absent
    change _ ≤ amount i (base _ i) - amount i (base _ k) at a
    rw [value_area p i _ (bf.valid _ _) (bf.ordered _ _),value_area p i _ (bf.valid _ _) (bf.ordered _ _)] at a
    exact a
  unfold execute
  rw [dif_pos chosen,dif_pos ready]
  apply embedBudget_ok
  apply Tables.runPlan_accounted t p meas insufficient corr sep child valid extra
  · intro old d turn al accounted prior div ef
    exact ⟨turn.commit_inventory t p corr sep accounted.outside al div ef prior.1,
      t.freeze_anchored _ _ _ old _ _ _ _ _ prior.2 strips⟩
  · intro k out finished
    have inv (old d) (h : extra old d) := h.1
    have settled := terminal_settled t p meas insufficient corr sep nonneg (fun _ => rfl)
      scale nf reg inv finished
    apply post work sel.order k out settled
    obtain ⟨old,d,h,r,_,_,_,_,_,_,tracked,rfl⟩ := finished
    exact t.freeze_anchored _ _ _ old _ _ _ _ _ tracked.2 strips
  · exact initially_released _
  · exact opening_accounted p meas _ _
  · exact ⟨opening_inventory p base bf complete facts cust work one chosen.2,opening_anchor work⟩

end AzizMackenzie.ExtractionMarks

