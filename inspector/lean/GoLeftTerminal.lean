import GoLeftExecution
import GoLeftClose
import GoLeftFreeTable
namespace AzizMackenzie.GoLeftPhysical
open Target Physical SuffixCut GoLeftControl ExtractionMarks Set MeasureTheory
variable {n : ℕ} {J : Type*} [DecidableEq J] {s : Snapshots J (Fin n) ℝ}

def exitGroup (order : Fin n → List (Fin n)) (k : Fin n) := insert k (order k).toFinset

structure Settled (p : Profile n) (U : Set ℝ) (u : Fin n → ℝ) (f : ℝ)
    (order : Fin n → List (Fin n)) (k : Fin n) (x : Ledger J n) : Prop where
  division : Main.Division (U \ area x.unassigned) (fun i => piece (x.assigned i))
  free : area x.unassigned ⊆ U
  fair : Main.EnvyFree p.μ (fun i => piece (x.assigned i))
  smallGroup : (exitGroup order k).card < n
  margin : ∀ i, i ∉ exitGroup order k → ∀ a ∈ exitGroup order k,
    (p.μ i).real (piece (x.assigned a)) + f^2*u i ≤ (p.μ i).real (piece (x.assigned i))

variable (t : Tables J n) (p : Profile n) (meas : s.Measured p.μ)
    (short : ∃ k, (s.extractors k).length<n-1)
local instance (i : Fin n) : IsFiniteMeasure (p.μ i) := p.finite i

theorem final_free (corr : Corresponds t s p) (old : Ledger J n) (d : Fin n → ℕ)
    (h : Equiv.Perm (Fin n)) :
    area (t.freeze (rotationOrders s short) d h old ∅ old.live ∅ none (fun _ => [])).unassigned =
      area old.unassigned ∪ loose (s:=s) (old.view d) h.symm := by
  change area (old.unassigned ++ _) = _
  rw [Tables.area_append]
  congr 1
  ext z
  simp only [Tables.area_flatMap,Finset.mem_toList,List.mem_finRange,true_and,
    t.scraps_geometry corr (rotationOrders s short) rfl,Finset.notMem_empty,false_and,
    if_false,diff_empty,loose,mem_pool,mem_iUnion,Equiv.symm_symm,Ledger.view]

theorem terminal_settled (corr : Corresponds t s p) (sep : SeparatedRows s) {f : ℝ} {u : Fin n → ℝ}
    (positive : ∀ i, 0 ≤ u i) (cap : ∀ i, meas.ceiling i = f*u i)
    (scale : f^2 ≤ Real.sqrt f - (n:ℝ)*f) (nf : 0 ≤ f)
    (big : ∀ i j k, i ≠ k → i ∉ s.extractors k →
      Real.sqrt f*u i ≤ (p.μ i).real (s.base j i) - (p.μ i).real (s.base j k))
    {U : Set ℝ} {extra : Ledger J n → (Fin n → ℕ) → Prop} {k : Fin n} {out : Ledger J n}
    (inventory : ∀ old d, extra old d → Inventory s U (area old.unassigned) (old.view d))
    (endState : Terminal t p meas short extra k out) : Settled p U u f s.extractors k out := by
  obtain ⟨old,d,who,r,eligible,last,bound,released,size,acc,tracked,rfl⟩ := endState
  let o := rotationOrders s short
  let h := r.after.symm
  let x := old.view d
  let out := t.freeze o d r.after old ∅ old.live ∅ none (fun _ => [])
  have inv := inventory old d tracked
  have avail (i : Fin n) : s.rank (h i) i ≤ x.depth (h i) := by
    have e := r.released released bound (h i)
    rw [position_eq] at e
    simpa [h,x,Ledger.view,Snapshots.rank] using e
  have atMost (i : Fin n) := (avail i).trans (bound _)
  have award : (fun i => piece (out.assigned i)) = finalBank (s:=s) x h := by
    funext i
    rw [show piece (out.assigned i) = _ from t.freeze_bank corr o rfl d r.after old ∅ old.live ∅ none (fun _ => []) i]
    simp [afterDeposit,finalBank,x,h,Ledger.view,piece]
  have back : area out.unassigned = area old.unassigned ∪ loose (s:=s) x h := final_free t p short corr old d r.after
  change Settled p U u f s.extractors k out
  constructor
  · rw [award,back]
    exact final_division x h atMost sep acc.outside acc.apart (fun i => ResidueLift.measurable_piece _) inv
  · rw [back]
    rintro z (hz|ret)
    · exact (inv.covered z).mpr (Or.inl hz)
    · exact (inv.covered z).mpr (Or.inr (Or.inr (loose_inside x h ret)))
  · rw [award]
    exact fun i a => final_envy meas x h avail bound sep acc.outside i a (acc.solvent i a)
  · have away : k ∉ (s.extractors k).toFinset := by simpa using s.no_owner k
    rw [exitGroup,Finset.card_insert_of_notMem away,List.toFinset_card_of_nodup (s.distinct k),←last]
    have e := eligible.2
    omega
  · intro i outside a inside
    have notin : i ≠ k ∧ i ∉ s.extractors k := by simpa [exitGroup] using outside
    have isin : a = k ∨ a ∈ s.extractors k := by simpa [exitGroup] using inside
    have rel := separating_rank r k a eligible last isin
    simp only [position_eq] at rel
    have remains : x.live.Nonempty := Finset.card_pos.mp (size ▸ GoLeft.stock_pos _)
    have margin := final_margin meas x h avail bound sep acc.outside i a k (acc.solvent i a)
      remains rel (gross:=Real.sqrt f*u i) (ceiling:=(n:ℝ)*(f*u i))
      (fun j _ => big i j k notin.1 notin.2) (fun j _ => by
        change (p.μ i).real (stripPrefix (s.strip j k) (d k)) ≤ _
        rw [prefix_value _ (s.strips_disjoint j k) (s.strip_meas j k)]
        calc
          _ ≤ (Finset.range (d k)).sum (fun _ => meas.ceiling i) := Finset.sum_le_sum
            fun b hb => meas.small i j k b ((Finset.mem_range.mp hb).trans_le (bound k))
          _ = (d k:ℝ)*(f*u i) := by simp [cap]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg nf (positive i))
            exact_mod_cast ((bound k).trans ((rotationOrders s short).shortLists k)).trans (Nat.sub_le n 1))
    have eq (a : Fin n) := congrFun award a
    rw [eq,eq]
    have step := mul_le_mul_of_nonneg_right scale (positive i)
    linarith only [step,margin,show (Real.sqrt f - (n:ℝ)*f)*u i = Real.sqrt f*u i - n*(f*u i) by ring]

end AzizMackenzie.GoLeftPhysical

