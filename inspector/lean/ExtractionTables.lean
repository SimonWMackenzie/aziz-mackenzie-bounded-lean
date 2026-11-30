import ExtractionStrips
import MarkedGeometry

/-! Recover a persistent measured table for every delimited extraction, including
empty strips and cuts on disconnected residues, using the cached prefixes alone. -/
namespace AzizMackenzie.ExtractionMarks
open Physical PhysicalTarget IntervalLists Target SuffixCut Set MeasureTheory

def area (xs : Table n) := region (xs.map Cell.ends)

theorem area_meas (xs : Table n) : MeasurableSet (area xs) := by
  induction xs with
  | nil => exact MeasurableSet.empty
  | cons c cs ih => exact measurableSet_Ioc.union ih

theorem area_pos {xs : Table n} {p : Profile n} (v : TableValid (profileVal p) xs) :
    area xs ⊆ Ioi 0 := by
  intro x hx
  obtain ⟨e,he,hx⟩ := region_mem.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  exact (v c hc).left.1.trans_lt hx.1

theorem value_area (p : Profile n) (j : Fin n) (xs : Table n)
    (v : TableValid (profileVal p) xs) (ord : Ordered (xs.map Cell.ends)) :
    amount j xs = (p.μ j).real (area xs) := by
  letI := p.atomless j
  exact (cached_union_value p j xs v ord).trans (measureReal_congr (region_closed_ae _ _).symm)

theorem split_right_area (xs : Table n) (ord : Ordered (xs.map Cell.ends)) (well : ∀ c ∈ xs, c.ends.1 ≤ c.ends.2) (x : ℝ)
    (cash : Fin n → ℝ) :
    area (MarkedGeometry.splitAt x cash xs).2 = area xs ∩ Ioi x := by
  induction xs with
  | nil => simp [MarkedGeometry.splitAt,area,region]
  | cons c cs ih =>
    have tail (z : ℝ) (hz : z ∈ area cs) : c.ends.2 < z := by
      obtain ⟨d,hd,hin⟩ := region_mem.mp hz
      exact ((List.pairwise_cons.mp ord).1 d hd).trans_lt hin.1
    have sorted := (List.pairwise_cons.mp ord).2
    by_cases front : x ≤ c.ends.1
    · rw [MarkedGeometry.splitAt,if_pos front]
      apply Set.Subset.antisymm _ Set.inter_subset_left
      intro z hz
      refine ⟨hz,?_⟩
      change z ∈ Ioc c.ends.1 c.ends.2 ∪ area cs at hz
      rcases hz with hc | ht
      · exact front.trans_lt hc.1
      · exact (front.trans (well c List.mem_cons_self)).trans_lt (tail z ht)
    · by_cases past : c.ends.2 < x
      · simp only [MarkedGeometry.splitAt,if_neg front,if_pos past]
        rw [ih sorted (fun d hd => well d (List.mem_cons_of_mem _ hd))]
        ext z
        change (_ ∧ _) ↔ ((z ∈ Ioc c.ends.1 c.ends.2 ∨ _) ∧ _)
        constructor
        · exact fun h => ⟨Or.inr h.1,h.2⟩
        · rintro ⟨hc|ht,hx⟩
          · exact False.elim ((not_lt_of_ge hc.2) (past.trans hx))
          · exact ⟨ht,hx⟩
      · simp only [MarkedGeometry.splitAt,if_neg front,if_neg past]
        ext z
        change (z ∈ Ioc x c.ends.2 ∨ z ∈ area cs) ↔
          ((z ∈ Ioc c.ends.1 c.ends.2 ∨ z ∈ area cs) ∧ x < z)
        constructor
        · rintro (hz|hz)
          · exact ⟨Or.inl ⟨(lt_of_not_ge front).trans hz.1,hz.2⟩,hz.1⟩
          · exact ⟨Or.inr hz,(le_of_not_gt past).trans_lt (tail z hz)⟩
        · rintro ⟨hc|ht,hx⟩
          · exact Or.inl ⟨hx,hc.2⟩
          · exact Or.inr ht

private theorem partition_area {xs ls rs : List Interval} (h : Partition xs ls rs) :
    region xs = region ls ∪ region rs := by
  induction h with
  | start xs => simp [region]
  | pass c h ih => simp only [region,ih,union_assoc]
  | inside a x b xs hax hxb =>
    simp only [region,union_empty]
    rw [←union_assoc,Ioc_union_Ioc_eq_Ioc hax hxb]

theorem partition_areas_disjoint {xs ls rs : List Interval} (h : Partition xs ls rs)
    (order : Ordered xs) : Disjoint (region ls) (region rs) := by
  apply disjoint_left.mpr
  intro z hl hr
  obtain ⟨a,ha,hza⟩ := region_mem.mp hl
  obtain ⟨b,hb,hzb⟩ := region_mem.mp hr
  exact (not_lt_of_ge (hza.2.trans (h.separates order a ha b hb))) hzb.1

theorem suffix_area (p : Profile n) (j : Fin n) (xs : Table n) (x : ℝ) :
    suffix p j xs x = (p.μ j).real (area xs ∩ Ioi x) := by
  letI := p.atomless j
  apply measureReal_congr
  exact ((region_closed_ae (p.μ j) _).inter (Ioi_ae_eq_Ici (μ := p.μ j) (a := x))).symm

theorem suffix_from_prefix (p : Profile n) (j : Fin n) {R : Set ℝ} (meas : MeasurableSet R)
    {lo hi : ℝ} (inc : lo ≤ hi) (t : Table n) (rt : area t = R ∩ Ioi lo)
    (total prefixValue : ℝ) (hu : total = (p.μ j).real R)
    (hb : prefixValue = (p.μ j).real (R ∩ Iic hi)) :
    total - prefixValue = suffix p j t hi := by
  letI := p.finite j
  have eq : (R ∩ Iic hi) ∪ (R ∩ Ioi hi) = R := by
    ext y
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (le_or_gt y hi).elim (fun a => Or.inl ⟨h,a⟩) (fun a => Or.inr ⟨h,a⟩)⟩
  have sep : Disjoint (R ∩ Iic hi) (R ∩ Ioi hi) :=
    disjoint_left.mpr fun y a b => (not_lt_of_ge (show y ≤ hi from a.2)) (show hi < y from b.2)
  have add := measureReal_union (μ := p.μ j) sep (meas.inter measurableSet_Ioi)
  rw [eq] at add
  have nested : (R ∩ Ioi lo) ∩ Ioi hi = R ∩ Ioi hi := by
    ext y
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,inc.trans_lt h.2⟩,h.2⟩⟩
  rw [hu,hb,suffix_area,rt,nested]
  linarith

structure Bundle (n : ℕ) where
  marker : Mark n
  table : Table n

/-- Each mark's prefix was measured from the beginning of the current batch.
Subtract it from the same total before decoding on the remaining table. -/
noncomputable def carve (total : Fin n → ℝ) (tail : Table n) :
    List (Mark n) → List (Bundle n) × Table n
  | [] => ([],tail)
  | m::ms =>
    let p := MarkedGeometry.splitAt m.endpoint (fun j => total j - m.values j) tail
    let t := carve total p.2 ms
    (⟨m,p.1⟩::t.1,t.2)

/-- Each actual cell list checks against the recorded physical piece and the next
residue. These equalities hold as sets with a consistent half-open convention. -/
inductive Carved {n : ℕ} (p : Profile n) (R : Set ℝ) :
    ℝ → List (Mark n) → List (Bundle n) → Table n → Prop
  | nil {lo last} (valid : TableValid (profileVal p) last)
      (ordered : Ordered (last.map Cell.ends)) (remaining : area last = R ∩ Ioi lo) :
      Carved p R lo [] [] last
  | cons {lo m ms xs tail last} (valid : TableValid (profileVal p) xs)
      (ordered : Ordered (xs.map Cell.ends)) (geometry : area xs = R ∩ Ioc lo m.endpoint)
      (rest : Carved p R m.endpoint ms tail last) :
      Carved p R lo (m::ms) (⟨m,xs⟩::tail) last

theorem carve_ok (p : Profile n) (R : Set ℝ) (meas : MeasurableSet R)
    (total : Fin n → ℝ) (hu : ∀ j, total j = (p.μ j).real R)
    (ms : List (Mark n)) (lo : ℝ) (tail : Table n)
    (valid : TableValid (profileVal p) tail) (ord : Ordered (tail.map Cell.ends))
    (rt : area tail = R ∩ Ioi lo) (starts : ∀ m ∈ ms, lo ≤ m.endpoint)
    (order : ms.Pairwise (fun a b => a.endpoint ≤ b.endpoint))
    (hb : ∀ m ∈ ms, ∀ j, m.values j = (p.μ j).real (R ∩ Iic m.endpoint)) :
    Carved p R lo ms (carve total tail ms).1 (carve total tail ms).2 := by
  induction ms generalizing lo tail with
  | nil => exact .nil valid ord rt
  | cons m ms ih =>
    let f := fun j => total j - m.values j
    let parts := MarkedGeometry.splitAt m.endpoint f tail
    have le := starts m List.mem_cons_self
    have h := MarkedGeometry.splitAt_ok p tail m.endpoint f valid ord
      (fun j => suffix_from_prefix p j meas le tail rt _ _ (hu j) (hb m List.mem_cons_self j))
    have hRight : area parts.2 = R ∩ Ioi m.endpoint := by
      rw [show area parts.2 = area tail ∩ Ioi m.endpoint from split_right_area tail ord (fun c hc => (valid c hc).order) _ f,rt]
      ext z
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,le.trans_lt a.2⟩,a.2⟩⟩
    have cover : area tail = area parts.1 ∪ area parts.2 := partition_area h.partition
    have sep : Disjoint (area parts.1) (area parts.2) := partition_areas_disjoint h.partition ord
    have hLeft : area parts.1 = R ∩ Ioc lo m.endpoint := by
      ext z
      constructor
      · intro hz
        have inside : z ∈ area tail := cover ▸ Or.inl hz
        rw [rt] at inside
        refine ⟨inside.1,inside.2,le_of_not_gt fun gt => ?_⟩
        exact (sep.notMem_of_mem_left hz) (hRight ▸ ⟨inside.1,gt⟩)
      · rintro ⟨hz,hlo,hhi⟩
        have inside : z ∈ area tail := rt ▸ ⟨hz,hlo⟩
        rw [cover] at inside
        exact inside.resolve_right fun hr => (not_lt_of_ge hhi) ((hRight ▸ hr).2)
    have o := List.pairwise_append.mp (h.partition.ordered ord)
    have mo := List.pairwise_cons.mp order
    exact .cons h.leftValid o.1 hLeft (ih m.endpoint parts.2 h.rightValid o.2.1 hRight
      mo.1 mo.2 (fun q hq => hb q (List.mem_cons_of_mem _ hq)))

end AzizMackenzie.ExtractionMarks

