import MainState

namespace AzizMackenzie.MainSchedule
open Target Physical Main MeasuredExits ExtractionMarks Set MeasureTheory ResidueLift

def withOrigin {n} (i : Fin n) (a : Allocation n) : Allocation n :=
  fun j => if j=i then Target.Cell.closed Target.start Target.start :: a j else a j

theorem withOrigin_ok {n} (v : Profile n) (one : Fin n) (a : Allocation n)
    (d : Division (Ioc (0:ℝ) 1) (holdings a)) (fair : EnvyFree v.μ (holdings a)) :
    IsAllocation v.μ (withOrigin one a) := by
  have mem (i : Fin n) (z : ℝ) : z ∈ piece (withOrigin one a i) ↔ i=one ∧ z=0 ∨ z∈holdings a i := by
    by_cases h : i=one <;> simp [withOrigin,h,piece,Target.Cell.points,Target.start,holdings]
  have mass (i j : Fin n) : (v.μ i).real (piece (withOrigin one a j)) = (v.μ i).real (holdings a j) := by
    letI := v.atomless i
    by_cases h : j=one
    · have ins : piece (withOrigin one a j) = insert 0 (holdings a j) := Set.ext (fun z => by simp [mem,h])
      rw [ins]
      exact measureReal_congr (insert_ae_eq_self _ _)
    · simp [withOrigin,h,holdings]
  refine ⟨?_,?_,fun i j => by simpa only [mass] using fair i j⟩
  · ext z
    change (z∈⋃ i, piece (withOrigin one a i)) ↔ z∈Icc (0:ℝ) 1
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      rcases (mem _ _).mp hi with ⟨_,rfl⟩|inPiece
      · exact ⟨le_rfl,zero_le_one⟩
      · exact ⟨(d.within i inPiece).1.le,(d.within i inPiece).2⟩
    · intro hz
      rcases hz.1.eq_or_lt with origin|pos
      · exact ⟨one,(mem _ _).mpr (Or.inl ⟨rfl,origin.symm⟩)⟩
      · have hh : z∈Ioc (0:ℝ) 1 := ⟨pos,hz.2⟩
        rw [←d.covers] at hh
        obtain ⟨i,hit⟩ := mem_iUnion.mp hh
        exact ⟨i,(mem _ _).mpr (Or.inr hit)⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro z hi hj
    rcases (mem _ _).mp hi with ⟨io,zero⟩|h
    · rcases (mem _ _).mp hj with ⟨jo,_⟩|h'
      · exact ne (io.trans jo.symm)
      · exact (d.within _ h').1.ne' zero
    · rcases (mem _ _).mp hj with ⟨_,zero⟩|h'
      · exact (d.within _ h).1.ne' zero
      · exact (d.disjoint _ _ ne).notMem_of_mem_left h h'

noncomputable def readUnit {n b} (next : Table n → Program n b) : Program n (b+n) :=
  CompileTrim.readCell Target.start finish (fun c => next [c])

theorem readUnit_ok {n b} (v : Profile n) (next : Table n → Program n b)
    (post : ∀ xs, MeasuredExits.Checked v xs → area xs = Ioc (0:ℝ) 1 → Verified v (next xs)) :
    Verified v (readUnit next) := by
  apply CompileTrim.readCell_ok v Target.start finish (by norm_num [Target.start,finish])
  intro c ends val
  apply post
  · exact ⟨fun d hd => (List.mem_singleton.mp hd) ▸ val,by simp [IntervalLists.Ordered]⟩
  · simp [area,ExtractionMarks.region,ends,Target.start,finish]

end AzizMackenzie.MainSchedule