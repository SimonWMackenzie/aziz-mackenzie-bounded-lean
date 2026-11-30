import SuffixCut

/-! Concrete four-agent marking queries, including raw zero thresholds and
empty suffixes. The state records the actual split, so the runner-up can
award its exact suffix and return its complementary prefix to the residue. -/
namespace AzizMackenzie.FourMarks
open Target MeasureTheory Set
abbrev A := Fin 4
abbrev Table := List (Physical.Cell 4)

/-- An empty suffix is the far-right endpoint of the physical cake. -/
def pos (r : Physical.Result 4) : ℝ :=
  match r.right with
  | [] => 1
  | c :: _ => c.ends.1

private theorem nonempty_support {V : A → Physical.Valuation} {i : A}
    {xs : Table} {t : ℝ} {r : Physical.Result 4} (h : Physical.Certified V i xs t r)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends)) (ne : r.right ≠ []) :
    SuffixCut.support r.right = SuffixCut.support xs ∩ Ici (pos r) := by
  cases hr : r.right with
  | nil => contradiction
  | cons c cs =>
    have hv := h.rightValid c (by simp [hr])
    have sorted := List.pairwise_append.mp (h.partition.ordered ord)
    have others : ∀ d ∈ cs.map Physical.Cell.ends, c.ends.2 ≤ d.1 :=
      (List.pairwise_cons.mp (by simpa [hr] using sorted.2.1 :
        (c.ends::cs.map Physical.Cell.ends).Pairwise (fun a b => a.2 ≤ b.1))).1
    have first : c.ends ∈ r.right.map Physical.Cell.ends := by simp [hr]
    have eqcover : SuffixCut.support xs = SuffixCut.support r.left ∪ SuffixCut.support r.right :=
      h.partition.carrier_eq
    have hp : pos r = c.ends.1 := by simp [hr,pos]
    rw [←hr]
    ext y
    constructor
    · intro hy
      refine ⟨?_,?_⟩
      · rw [eqcover]; exact Or.inr hy
      · obtain ⟨d,hd,hy⟩ := IntervalLists.mem_carrier.mp hy
        rw [hp]
        change c.ends.1 ≤ y
        simp only [hr,List.map_cons,List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hy.1
        · exact hv.order.trans ((others d hd).trans hy.1)
    · rintro ⟨hy,lb⟩
      rw [eqcover] at hy
      rcases hy with hl | hrmem
      · obtain ⟨d,hd,hy⟩ := IntervalLists.mem_carrier.mp hl
        have bound := h.partition.separates ord d hd c.ends first
        change pos r ≤ y at lb
        rw [hp] at lb
        have he : y = c.ends.1 := le_antisymm (hy.2.trans bound) lb
        apply IntervalLists.mem_carrier.mpr
        subst y
        exact ⟨c.ends,first,le_rfl,hv.order⟩
      · exact hrmem

theorem physical_values (P : Profile 4) {i : A} {xs : Table} {t : ℝ}
    {r : Physical.Result 4} (table : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (h : Physical.Certified (PhysicalTarget.profileVal P) i xs t r)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends)) (j : A) :
    Physical.amount j r.right = SuffixCut.suffix P j xs (pos r) := by
  letI := P.finite j
  letI := P.atomless j
  by_cases empty : r.right = []
  · have hp : pos r = 1 := by simp [pos,empty]
    have negligible : (P.μ j) (SuffixCut.support xs ∩ Ici 1) = 0 := by
      apply measure_mono_null (t := ({1} : Set ℝ)) _ (measure_singleton _)
      intro x hx
      obtain ⟨d,hd,xd⟩ := IntervalLists.mem_carrier.mp hx.1
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
      exact mem_singleton_iff.mpr (le_antisymm (xd.2.trans (table c hc).right.2) hx.2)
    simp [empty,Physical.amount,hp,SuffixCut.suffix,measureReal_def,negligible]
  · have ordered := List.pairwise_append.mp (h.partition.ordered ord)
    rw [PhysicalTarget.cached_union_value P j r.right h.rightValid ordered.2.1]
    exact congrArg (P.μ j).real (nonempty_support h ord empty)

structure Request where
  agent : A
  piece : Table
  threshold : ℝ

def Legal (P : Profile 4) (q : Request) : Prop :=
  Physical.TableValid (PhysicalTarget.profileVal P) q.piece ∧
  IntervalLists.Ordered (q.piece.map Physical.Cell.ends) ∧
    0 ≤ q.threshold ∧ q.threshold ≤ Physical.amount q.agent q.piece

def Answered (P : Profile 4) (q : Request) (r : Physical.Result 4) : Prop :=
  Physical.Certified (PhysicalTarget.profileVal P) q.agent q.piece
    (Physical.amount q.agent q.piece - q.threshold) r ∧
  Physical.amount q.agent r.right = q.threshold ∧
  ∀ j, Physical.amount j r.right = SuffixCut.suffix P j q.piece (pos r)

def height (k : ℕ) : List Request → ℕ
  | [] => k
  | _ :: tail => height k tail + 5

/-- Mark all effective contests on copies of their original measured
labels, retaining query-realized prefixes and suffixes for the chosen
runner-up. Provisional marks here use the full evaluation cache. -/
noncomputable def collect {k : ℕ} : (qs : List Request) →
    (List (Physical.Result 4) → Program 4 k) → Program 4 (height k qs)
  | [], next => next []
  | q :: tail, next =>
    CompileTrim.split q.agent q.piece (Physical.amount q.agent q.piece - q.threshold)
      (fun r => collect tail (fun rs => next (r::rs)))

theorem collect_ok {k : ℕ} (P : Profile 4) (qs : List Request)
    (legal : ∀ q ∈ qs, Legal P q) (next : List (Physical.Result 4) → Program 4 k)
    (post : ∀ rs, List.Forall₂ (Answered P) qs rs → Verified P (next rs)) :
    Verified P (collect qs next) := by
  induction qs generalizing next with
  | nil => exact post [] .nil
  | cons q tail ih =>
    obtain ⟨table,ord,hn,hf⟩ := legal q (by simp)
    apply CompileTrim.trim_ok P q.agent q.piece q.threshold table hn hf
    intro r h mass
    apply ih (fun z hz => legal z (List.mem_cons_of_mem _ hz))
    intro rs hrs
    exact post (r::rs) (.cons ⟨h,mass,physical_values P table h ord⟩ hrs)

theorem height_eq (k : ℕ) (qs : List Request) : height k qs = k + qs.length * 5 := by
  induction qs with
  | nil => simp [height]
  | cons q tail ih => simp [height,ih,Nat.add_mul,Nat.add_assoc]

end AzizMackenzie.FourMarks

