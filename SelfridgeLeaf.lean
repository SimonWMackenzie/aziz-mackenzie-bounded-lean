import SelfridgeBlocks
import SelfridgeValues

/-! # Physical return of the three-agent Selfridge--Conway protocol

A recipient receives one main piece and one part of the trimmings.
The list returned to the Robertson--Webb machine uses the endpoint
convention of each block. -/

namespace AzizMackenzie.Selfridge

open Set MeasureTheory Target

/-- Relabelling a physical partition assigns each of its pieces once. -/
theorem reindex_parts {J K : Type*} {R : Set ℝ} {p : J → Block}
    (h : Main.Division R (fun j => (p j).pts)) (e : K ≃ J) :
    Main.Division R (fun k => (p (e k)).pts) := by
  refine ⟨fun k => h.measurable (e k), ?_, ?_⟩
  · intro i j hij
    exact h.disjoint _ _ (fun eq => hij (e.injective eq))
  · rw [← h.covers]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨e k, hk⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm j, by simpa using hj⟩

def leafAllocation (main scraps : Fin 3 → Block) : Allocation 3 :=
  fun i => [(main i).cell, (scraps i).cell]

theorem leaf_points (main scraps : Fin 3 → Block) (i : Fin 3) :
    piece (leafAllocation main scraps i) =
      Main.combine (fun j => (main j).pts) (fun j => (scraps j).pts) i := by
  simp [leafAllocation, piece, Main.combine, Block.pts]

theorem leaf_ok (v : Profile 3) (main scraps : Fin 3 → Block)
    (C : Set ℝ) (pool : Block) (h d : Fin 3)
    (hm : Main.Division C (fun i => (main i).pts))
    (hs : Main.Division pool.pts (fun i => (scraps i).pts))
    (separate : Disjoint C pool.pts) (cover : C ∪ pool.pts = cake)
    (roles : (h = 1 ∧ d = 2) ∨ (h = 2 ∧ d = 1))
    (main_best : ∀ i j, i ≠ 0 → (main j).mass (v.μ i) ≤ (main i).mass (v.μ i))
    (cutter_equal : (main d).mass (v.μ 0) = (main 0).mass (v.μ 0))
    (cutter_trim : (main h).mass (v.μ 0) + pool.mass (v.μ 0) = (main 0).mass (v.μ 0))
    (holder_chooses : ∀ j, (scraps j).mass (v.μ h) ≤ (scraps h).mass (v.μ h))
    (cutter_chooses : (scraps d).mass (v.μ 0) ≤ (scraps 0).mass (v.μ 0))
    (equal_scraps : ∀ j, (scraps j).mass (v.μ d) = (scraps d).mass (v.μ d)) :
    IsAllocation v.μ (leafAllocation main scraps) := by
  letI (i : Fin 3) : IsFiniteMeasure (v.μ i) := v.finite i
  obtain ⟨hh, ef⟩ := finish_physical v.μ hm hs separate h d roles
    main_best cutter_equal cutter_trim holder_chooses cutter_chooses equal_scraps
  unfold IsAllocation
  simp only [leaf_points]
  exact ⟨hh.covers.trans cover, hh.disjoint, ef⟩

end AzizMackenzie.Selfridge

