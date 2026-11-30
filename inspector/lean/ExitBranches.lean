import ExitTests

namespace AzizMackenzie.MeasuredExits
open Target Physical ExtractionMarks Main ResidueLift Set MeasureTheory

/-- The dominance branch spends only the recursive query budget. The
previous holdings are already physical cell lists. -/
noncomputable def dominantBranch {n k b} (D : Finset (Fin n)) (R : Table n) (a : Allocation n)
    (child : Program D.card k) (next : Allocation n → Program n b) : Program n (k*2+b) :=
  dominanceCall (groupEmbedding D) (rows R) a child next

theorem dominantBranch_ok {n k b} (v : Profile n) (D : Finset (Fin n)) (R : Table n)
    (hr : Checked v R) (a : Allocation n) {C : Set ℝ} (ha : Division C (holdings a))
    (apart : Disjoint C (area R)) (fair : EnvyFree v.μ (holdings a)) (margin : Fin n → Fin n → ℝ)
    (bound : ∀ i, i ∉ D → ∀ j ∈ D, margin i j ≤
      (v.μ i).real (holdings a i) - (v.μ i).real (holdings a j))
    (test : dominated D margin R = true) (child : Program D.card k)
    (child_ok : ∀ u : Profile D.card, Verified u child)
    (next : Allocation n → Program n b)
    (post : ∀ out, Division (C ∪ area R) (holdings out) → EnvyFree v.μ (holdings out) →
      Verified v (next out)) : Verified v (dominantBranch D R a child next) := by
  have regionEq := physical_region v R hr
  have dom := dominance_test_sound v a D R hr margin bound test
  apply dominanceCall_ok v (groupEmbedding D) (rows R) (rows_checked v R hr) a ha
  · rwa [regionEq]
  · exact fair
  · simpa only [groupEmbedding_range, Finset.mem_coe, regionEq] using dom
  · exact child_ok _
  · simpa only [regionEq] using post

/-- A discrepancy exit makes two child calls, then adds their complete
physical division of the residual cake to the parent's earlier awards. -/
noncomputable def discrepantBranch {n k t b} (E R : Table n) (a : Allocation n)
    (left : Program (highGroup E R).card k) (right : Program ((highGroup E R)ᶜ).card t)
    (next : Allocation n → Program n b) : Program n (k*2+(t*2+b)) :=
  discrepancyCalls (groupEmbedding (highGroup E R)) (groupEmbedding (highGroup E R)ᶜ)
    (rows E) (rows R) left right (fun out => next (join a out))

theorem discrepantBranch_ok {n k t b} (hn : 0 < n) (v : Profile n) (E R : Table n)
    (he : Checked v E) (hr : Checked v R) (stop : middleGroup E R = ∅)
    (a : Allocation n) {C : Set ℝ} (ha : Division C (holdings a)) (fair : EnvyFree v.μ (holdings a))
    (dispute : Disjoint (area E) (area R)) (prior : Disjoint C (area E ∪ area R))
    (left : Program (highGroup E R).card k) (right : Program ((highGroup E R)ᶜ).card t)
    (left_ok : ∀ u : Profile (highGroup E R).card, Verified u left)
    (right_ok : ∀ u : Profile ((highGroup E R)ᶜ).card, Verified u right)
    (next : Allocation n → Program n b)
    (post : ∀ out, Division (C ∪ (area E ∪ area R)) (holdings out) →
      EnvyFree v.μ (holdings out) → Verified v (next out)) :
    Verified v (discrepantBranch E R a left right next) := by
  have eqE := physical_region v E he
  have eqR := physical_region v R hr
  obtain ⟨high,low⟩ := discrepancy_test_sound hn v E R he hr stop
  apply discrepancyCalls_ok v _ _ (complementary_groups _) (rows E) (rows R)
    (rows_checked v E he) (rows_checked v R hr)
  · rwa [eqE,eqR]
  · simpa only [eqE,eqR,groupEmbedding_range,Finset.mem_coe] using high
  · simpa only [eqE,eqR,groupEmbedding_range,Finset.mem_coe] using low
  · exact left_ok _
  · exact right_ok _
  · intro out dout eout
    rw [eqE,eqR] at dout
    obtain ⟨div,envy⟩ := join_fair v a out ha dout prior fair eout
    exact post _ div envy

end AzizMackenzie.MeasuredExits

