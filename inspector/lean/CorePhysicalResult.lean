import SubCoreActual
import CorePhysicalFacts

namespace AzizMackenzie.SubCoreMachine
open Target Records Physical PhysicalTarget SuffixCut IntervalLists CoreGridGeometry ExtractionMarks
variable {n b : ℕ}

structure CertifiedCore (v : Profile n) (cutter : Id n) (input : Table n) (out : PhysicalReply n) : Prop where
  distribution : Distribution v input out.assigned out.residue
  envy : ∀ i j, amount i (out.assigned j) ≤ amount i (out.assigned i)
  complete : ∃ (t : Id n → Table n) (k l j : Id n), Grid v cutter input t ∧ k ≠ l ∧ j ≠ cutter ∧
    out.assigned cutter = t k ∧ out.assigned j = t l ∧
    amount cutter (out.assigned cutter) = amount cutter input / n ∧
    amount cutter (out.assigned j) = amount cutter input / n

theorem CertifiedCore.physical_envy {v : Profile n} {cutter : Id n} {input out}
    (h : CertifiedCore v cutter input out) (i j : Id n) :
    (v.μ i).real (area (out.assigned j)) ≤ (v.μ i).real (area (out.assigned i)) := by
  have cash (k : Id n) := value_area v i (out.assigned k) (h.distribution.valid k) (h.distribution.ordered k)
  rw [←cash j,←cash i]
  exact h.envy i j

theorem CertifiedCore.two_whole {v : Profile n} {cutter : Id n} {input out}
    (h : CertifiedCore v cutter input out) (valid : TableValid (profileVal v) input)
    (ord : Ordered (input.map Cell.ends)) :
    ∃ j ≠ cutter, (v.μ cutter).real (area (out.assigned cutter)) = (v.μ cutter).real (area input)/n ∧
      (v.μ cutter).real (area (out.assigned j)) = (v.μ cutter).real (area input)/n := by
  obtain ⟨_,_,_,j,_,_,ne,_,_,x,y⟩ := h.complete
  have cash (k : Id n) := value_area v cutter (out.assigned k) (h.distribution.valid k) (h.distribution.ordered k)
  exact ⟨j,ne,by rw [←cash,←value_area v cutter input valid ord]; exact x,
    by rw [←cash,←value_area v cutter input valid ord]; exact y⟩

theorem decode_ok (v : Profile n) (two : 2 ≤ n) (cutter : Id n) (input : Table n)
    (t : Id n → Table n) (grid : Grid v cutter input t) (r : Reply n)
    (p : Progress v t ⟨0,RootMeasured.initial t⟩ (rootRequest cutter) (rootRequest cutter).agents r) :
    ∃ out, decode cutter t r = some out ∧ CertifiedCore v cutter input out := by
  obtain ⟨a⟩ := assign_exists cutter t r p.good p.roster
  refine ⟨a.result,a.decoded,a.distribution grid p.good p.config,a.fair grid p.good p.config p.changes,?_⟩
  have nonempty : (rootRequest cutter).agents ≠ [] := by
    let z : Fin n := ⟨0,by omega⟩
    let o : Fin n := ⟨1,by omega⟩
    have zo : z ≠ o := fun e => by have := congrArg Fin.val e; simp [z,o] at this
    have existsOther : ∃ i : Fin n, i ≠ cutter := by
      by_cases h : z = cutter
      · exact ⟨o,fun e => zo (h.trans e.symm)⟩
      · exact ⟨z,h⟩
    obtain ⟨i,hi⟩ := existsOther
    have member : i ∈ (rootRequest cutter).agents := by simp [rootRequest,hi]
    intro e
    rw [e] at member
    cases member
  obtain ⟨h,hh,whole⟩ := p.whole nonempty
  have hi : h.agent ≠ cutter := by
    have mem := (p.roster.member _).mp (has_holder hh)
    simpa [rootRequest] using mem
  have eq : a.choose h.agent hi = h := List.inj_on_of_nodup_map p.good.agents (a.mem _ hi) hh (a.owner _ hi)
  have ht := (a.picked p.good _ hi).2
  rw [eq,whole] at ht
  change a.result.assigned h.agent = (materialize t r.world h.label (2*h.label.val)).2 at ht
  rw [materialize_whole p.changes] at ht
  have ct : a.result.assigned cutter = t a.spare := by simp [Assignment.result,assignedTable]
  have diff : a.spare ≠ h.label := by
    intro same
    have used : occupied r.hands a.spare = true := occupied_iff.mpr (List.mem_map.mpr ⟨h,hh,same.symm⟩)
    simp [a.vacant] at used
  exact ⟨t,_,_,h.agent,grid,diff,hi,ct,ht,ct ▸ grid.equal _,ht ▸ grid.equal _⟩

theorem measuredCore_ok (v : Profile n) (two : 2 ≤ n) (cutter : Id n) (input : Table n)
    (valid : TableValid (profileVal v) input) (ordered : Ordered (input.map Cell.ends))
    (error : Failure → Program n b) (next : PhysicalReply n → Program n b)
    (post : ∀ out, CertifiedCore v cutter input out → Verified v (next out)) :
    Verified v (measuredCore cutter input error next) := by
  unfold measuredCore
  apply ResidueGrid.equalParts_ok v cutter (n-1) input valid
  intro ls len chain
  have size : n-1+1 = n := by omega
  have denom : ((n-1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast size
  rw [denom] at chain
  let t := labels ls
  have grid := of_chain v cutter (len.trans size) chain ordered
  unfold core
  apply compile_ok v t grid.valid grid.ordered error _ _ (run_bounded _ _ _ (root_small cutter))
    (concrete_root v cutter t grid.valid grid.ordered)
  intro r feasible
  obtain ⟨out,found,certificate⟩ := decode_ok v two cutter input t grid r feasible
  change Verified v (match decode cutter t r with | none => error .noFreeLabel | some x => next x)
  rw [found]
  exact post _ certificate

/-- Every admitted run of the compiled physical query tree, including its
continuation, obeys its hard type index. This also counts the physical grid cuts. -/
theorem measuredCore_queries (v : Profile n) (two : 2 ≤ n) (cutter : Id n) (input : Table n)
    (valid : TableValid (profileVal v) input) (ordered : Ordered (input.map Cell.ends))
    (error : Failure → Program n b) (next : PhysicalReply n → Program n b)
    (post : ∀ out, CertifiedCore v cutter input out → Verified v (next out))
    {q allocation} (r : Runs v (measuredCore cutter input error next) q allocation) :
    q ≤ b + passes n (n+1) * (n*n*(n+1)) + (n-1)*(n+1) := by
  have bound := (run_correct r (measuredCore_ok v two cutter input valid ordered error next post)).1
  simpa [ResidueGrid.height_eq,quota] using bound

end AzizMackenzie.SubCoreMachine

