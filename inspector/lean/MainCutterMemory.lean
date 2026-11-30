import MainSnapshots
import CutterGap

namespace AzizMackenzie.MainSchedule
open Target Physical ResidueLift Main MeasuredExits ExtractionMarks Set MeasureTheory

structure WholeRow {n} (base : Fin n → Table n) (p : Profile n) (U : Set ℝ) : Prop where
  witnesses : ∃ c a old, a ≠ c ∧ (p.μ c).real U ≤ old ∧
    amount c (base a) = amount c (base c) ∧
    old + ∑ k, amount c (base k) = (n:ℝ) * amount c (base c)

theorem Local.whole_row {n} {v : Profile n} {i xs a} (hn : 0<n) (h : Local v i xs a)
    (ch : MeasuredExits.Checked v xs) :
    WholeRow a.assigned v (area a.remainder) := by
  letI := v.finite i
  obtain ⟨j,ne,own,other⟩ := h.full
  refine ⟨i,j,_,ne,le_rfl,other.trans own.symm,?_⟩
  have part := measureReal_iUnion_fintype (μ:=v.μ i) h.partition.disjoint h.partition.measurable
  have split := measureReal_union (μ:=v.μ i) h.disjoint (area_meas _)
  rw [←h.cover,part] at split
  have val (j : Fin n) := value_area v i _ (h.share j).valid (h.share j).ordered
  have valSum := Finset.sum_congr rfl (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) => val k)
  rw [valSum,own, value_area v i xs ch.valid ch.ordered]
  have pos : 0<(n:ℝ) := by exact_mod_cast hn
  rw [show (n:ℝ)*((v.μ i).real (area xs)/(n:ℝ)) = (v.μ i).real (area xs) by field_simp]
  linarith

theorem WholeRow.subset {n} {p : Profile n} {base : Fin n → Table n} {big small : Set ℝ}
    (h : WholeRow base p big) (le : small ⊆ big) : WholeRow base p small := by
  obtain ⟨c,a,old,ne,bound,eq,balance⟩ := h
  letI := p.finite c
  exact ⟨c,a,old,ne,(measureReal_mono le).trans bound,eq,balance⟩

theorem Generated.whole_rows {n} {v : Profile n} {hn first st k base last}
    (g : Generated v hn first st k base last) (ch : MeasuredExits.Checked v st.remaining) :
    ∀ j, WholeRow (base j) v (area last.remaining) := by
  induction g with
  | nil => exact fun j => j.elim0
  | @step first st k a base last call rest ih =>
    exact Fin.cases ((call.whole_row hn ch).subset rest.subset.1) (ih call.rest)

theorem current_whole_rows {n} {v : Profile n} {hn first st k base last} {W x}
    (g : Generated v hn first st k base last) (ch : MeasuredExits.Checked v st.remaining)
    (start : Good v W last) (old : Archive v last x) (now : Good v W x.toState) (j : Fin k) :
    WholeRow (base j) v (area x.remaining) :=
  (g.whole_rows ch j).subset (old.residue_sub start now)

end AzizMackenzie.MainSchedule