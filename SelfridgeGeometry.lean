import SelfridgeQueries
import Main

/-! Exact coverage and disjointness of a three-way split, an arbitrary reordering
of those three pieces, and a trim set aside temporarily in Selfridge--Conway. -/

namespace AzizMackenzie.Selfridge
open Set MeasureTheory Target

def Three.atIdx {α : Type*} (p : Three α) : Fin 3 → α := ![p.first, p.second, p.third]

private theorem iunion_three {X : Type*} (f : Fin 3 → Set X) :
    (⋃ i, f i) = (f 0 ∪ f 1) ∪ f 2 := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem ThirdsDivision (p : Block) (x y : Point)
    (ha : p.a ≤ x) (hm : x ≤ y) (hb : y ≤ p.b) :
    let q : Three Block := ⟨p.left x, (p.right x).left y, (p.right x).right y⟩
    Main.Division p.pts (fun i => (q.atIdx i).pts) := by
  let q : Three Block := ⟨p.left x, (p.right x).left y, (p.right x).right y⟩
  change Main.Division p.pts (fun i => (q.atIdx i).pts)
  obtain ⟨hu,hd⟩ := p.split_sets x ha (hm.trans hb)
  obtain ⟨hu',hd'⟩ := (p.right x).split_sets y hm hb
  have hsub₁ : ((p.right x).left y).pts ⊆ (p.right x).pts :=
    hu' ▸ Set.subset_union_left
  have hsub₂ : ((p.right x).right y).pts ⊆ (p.right x).pts :=
    hu' ▸ Set.subset_union_right
  have h01 := hd.mono_right hsub₁
  have h02 := hd.mono_right hsub₂
  refine ⟨fun i => (q.atIdx i).measurable_pts, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [q,Three.atIdx,disjoint_comm]
  · rw [iunion_three]
    change ((p.left x).pts ∪ ((p.right x).left y).pts) ∪ ((p.right x).right y).pts = p.pts
    rw [Set.union_assoc,hu',hu]

/-- Reindexing the actual physical assignment preserves its partition. -/
theorem order_division {C : Set ℝ} (p : Three Block) (order : OrderThree)
    (hp : Main.Division C (fun i => (p.atIdx i).pts)) :
    Main.Division C (fun i => ((order.apply p).atIdx i).pts) := by
  have h01 := hp.disjoint 0 1 (by decide)
  have h02 := hp.disjoint 0 2 (by decide)
  have h12 := hp.disjoint 1 2 (by decide)
  have hc := hp.covers
  rw [iunion_three] at hc
  refine ⟨fun i => ((order.apply p).atIdx i).measurable_pts, ?_, ?_⟩
  · intro i j hn
    cases order <;> fin_cases i <;> fin_cases j <;>
      simp_all [Three.atIdx,OrderThree.apply,disjoint_comm]
  · rw [iunion_three]
    cases order <;> simpa [Three.atIdx,OrderThree.apply,Set.union_comm,
      Set.union_left_comm,Set.union_assoc] using hc

/-- Replace the holder's original piece by its trimmed left part. The right
part is exactly the omitted set, with no loss or duplication at endpoints. -/
theorem trim_division {C : Set ℝ} (p : Fin 3 → Block) (h : Fin 3) (x : Point)
    (hp : Main.Division C (fun i => (p i).pts)) (ha : (p h).a ≤ x) (hb : x ≤ (p h).b) :
    let l := (p h).left x
    let r := (p h).right x
    Main.Division (C \ r.pts) (fun i => (if i = h then l else p i).pts) ∧
    Disjoint (C \ r.pts) r.pts ∧ (C \ r.pts) ∪ r.pts = C := by
  dsimp only
  obtain ⟨hu,hd⟩ := (p h).split_sets x ha hb
  have split_mem (z : ℝ) : z ∈ (p h).pts ↔ z ∈ ((p h).left x).pts ∨ z ∈ ((p h).right x).pts := by
    rw [← hu]; rfl
  have subL : ((p h).left x).pts ⊆ (p h).pts := hu ▸ Set.subset_union_left
  have subR : ((p h).right x).pts ⊆ (p h).pts := hu ▸ Set.subset_union_right
  have sh (i : Fin 3) :
      (if i = h then (p h).left x else p i).pts ⊆ (p i).pts := by
    split <;> rename_i e
    · simpa [e] using subL
    · exact Set.Subset.rfl
  have child : Main.Division (C \ ((p h).right x).pts)
      (fun i => (if i = h then (p h).left x else p i).pts) := by
    refine ⟨fun i => Block.measurable_pts _, ?_, ?_⟩
    · intro i j hij
      exact (hp.disjoint i j hij).mono (sh i) (sh j)
    · ext z
      simp only [Set.mem_iUnion,Set.mem_diff]
      constructor
      · rintro ⟨i,hi⟩
        refine ⟨hp.within i (sh i hi), ?_⟩
        by_cases he : i = h
        · subst i
          simp only [if_true] at hi
          exact (Set.disjoint_left.mp hd) hi
        · simp only [if_neg he] at hi
          exact fun hz => (Set.disjoint_left.mp (hp.disjoint i h he)) hi (subR hz)
      · rintro ⟨hz,hn⟩
        rw [← hp.covers] at hz
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
        refine ⟨i,?_⟩
        by_cases he : i = h
        · subst i
          simp only [if_true]
          exact ((split_mem _).mp hi).resolve_right hn
        · simpa [he] using hi
  have contained : ((p h).right x).pts ⊆ C := subR.trans (hp.within h)
  exact ⟨child,Set.disjoint_left.mpr (fun _ hz hr => hz.2 hr),
    Set.diff_union_of_subset contained⟩

end AzizMackenzie.Selfridge
