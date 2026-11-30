import SuffixCut

/-! Recover the measured prefix and suffix at a named physical mark using
only the cached interval table and the already recorded suffix values. -/
namespace AzizMackenzie.MarkedGeometry

open Set IntervalLists Physical SuffixCut Target
variable {n : ℕ}

noncomputable def splitAt (x : ℝ) (saved : Fin n → ℝ) :
    Table n → Table n × Table n
  | [] => ([],[])
  | c::cs =>
    if x ≤ c.ends.1 then ([],c::cs)
    else if c.ends.2 < x then
      let p := splitAt x saved cs
      (c::p.1,p.2)
    else
      let rightMass := fun j => saved j - amount j cs
      ([⟨(c.ends.1,x), fun j => c.cached j - rightMass j⟩],
       ⟨(x,c.ends.2),rightMass⟩::cs)

structure Pieces (p : Profile n) (xs : Table n) (x : ℝ) (left right : Table n) : Prop where
  partition : Partition (xs.map Cell.ends) (left.map Cell.ends) (right.map Cell.ends)
  leftValid : TableValid (PhysicalTarget.profileVal p) left
  rightValid : TableValid (PhysicalTarget.profileVal p) right
  geometry : support right = support xs ∩ Ici x

private theorem tail_above {c : Physical.Cell n} {cs : Table n}
    (ord : Ordered ((c::cs).map Cell.ends)) {x : ℝ} (hx : x ∈ support cs) :
    c.ends.2 ≤ x := by
  obtain ⟨d,hd,hin⟩ := mem_carrier.mp hx
  exact ((List.pairwise_cons.mp ord).1 d hd).trans hin.1

private theorem from_front {c : Physical.Cell n} {cs : Table n} {x : ℝ}
    (ord : Ordered ((c::cs).map Cell.ends)) (well : c.ends.1 ≤ c.ends.2) (before : x ≤ c.ends.1) :
    support (c::cs) = support (c::cs) ∩ Ici x := by
  apply Set.Subset.antisymm _ Set.inter_subset_left
  intro z hz
  refine ⟨hz,?_⟩
  change z ∈ Icc c.ends.1 c.ends.2 ∪ support cs at hz
  rcases hz with h | h
  · exact before.trans h.1
  · exact (before.trans well).trans (tail_above ord h)

private theorem beyond_front {c : Physical.Cell n} {cs : Table n} {x : ℝ}
    (beyond : c.ends.2 < x) :
    support cs ∩ Ici x = support (c::cs) ∩ Ici x := by
  ext z
  change (_ ∧ _) ↔ ((z ∈ Icc c.ends.1 c.ends.2 ∨ _) ∧ _)
  constructor
  · exact fun h => ⟨.inr h.1,h.2⟩
  · rintro ⟨h,hx⟩
    rcases h with h | h
    · exact ((not_le_of_gt beyond) (hx.trans h.2)).elim
    · exact ⟨h,hx⟩

private theorem inside_front {c : Physical.Cell n} {cs : Table n} {x : ℝ}
    (ord : Ordered ((c::cs).map Cell.ends)) (left : c.ends.1 ≤ x) (right : x ≤ c.ends.2)
    (v : Fin n → ℝ) :
    support (⟨(x,c.ends.2),v⟩::cs) = support (c::cs) ∩ Ici x := by
  ext z
  change (z ∈ Icc x c.ends.2 ∨ z ∈ support cs) ↔ ((z ∈ Icc c.ends.1 c.ends.2 ∨ _) ∧ x ≤ z)
  constructor
  · rintro (h | h)
    · exact ⟨.inl ⟨left.trans h.1,h.2⟩,h.1⟩
    · exact ⟨.inr h,right.trans (tail_above ord h)⟩
  · rintro ⟨h,hx⟩
    rcases h with h | h
    · exact .inl ⟨hx,h.2⟩
    · exact .inr h

theorem splitAt_ok (p : Profile n) (xs : Table n) (x : ℝ) (saved : Fin n → ℝ)
    (valid : TableValid (PhysicalTarget.profileVal p) xs) (ord : Ordered (xs.map Cell.ends))
    (values : ∀ j, saved j = suffix p j xs x) :
    Pieces p xs x (splitAt x saved xs).1 (splitAt x saved xs).2 := by
  induction xs with
  | nil =>
    refine ⟨.start [],valid,valid,?_⟩
    simp [splitAt,support,carrier]
  | cons c cs ih =>
    have hc := valid c List.mem_cons_self
    have ht : TableValid (PhysicalTarget.profileVal p) cs :=
      fun d hd => valid d (List.mem_cons_of_mem _ hd)
    have sorted := (List.pairwise_cons.mp ord).2
    by_cases before : x ≤ c.ends.1
    · simp only [splitAt,if_pos before]
      exact ⟨.start _,by simp [TableValid],valid,from_front ord hc.order before⟩
    rw [splitAt,if_neg before]
    by_cases past : c.ends.2 < x
    · rw [if_pos past]
      have rel := beyond_front (cs:=cs) past
      have prior := ih ht sorted (fun j => (values j).trans (congrArg (p.μ j).real rel.symm))
      refine ⟨.pass c.ends prior.partition,?_,prior.rightValid,prior.geometry.trans rel⟩
      intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact hc
      · exact prior.leftValid _ h
    · rw [if_neg past]
      have lo := (lt_of_not_ge before).le
      have hi := le_of_not_gt past
      have ux : x ∈ UnitCake := ⟨hc.left.1.trans lo,hi.trans hc.right.2⟩
      let mass := fun (j : Fin n) => (PhysicalTarget.profileVal p j).mass x c.ends.2
      let r : Physical.Cell n := ⟨(x,c.ends.2),mass⟩
      have rv : r.Valid (PhysicalTarget.profileVal p) := ⟨ux,hc.right,hi,fun _ => rfl⟩
      have tails : TableValid (PhysicalTarget.profileVal p) (r::cs) := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | h
        · exact rv
        · exact ht _ h
      have sorted' : Ordered ((r::cs).map Cell.ends) :=
        List.pairwise_cons.mpr ⟨(List.pairwise_cons.mp ord).1,sorted⟩
      have geom := inside_front ord lo hi mass
      have cash (j : Fin n) : saved j - amount j cs = mass j := by
        have eq := PhysicalTarget.cached_union_value p j (r::cs) tails sorted'
        change mass j + amount j cs = (p.μ j).real (support (r::cs)) at eq
        have values_j := values j
        change saved j = (p.μ j).real (support (c::cs) ∩ Ici x) at values_j
        rw [geom] at eq
        linarith
      refine ⟨.inside _ _ _ _ lo hi,?_,?_,inside_front ord lo hi _⟩
      · intro d hd
        obtain rfl := List.mem_singleton.mp hd
        refine ⟨hc.left,ux,lo,?_⟩
        intro j
        change c.cached j - (saved j - amount j cs) = _
        rw [cash,hc.values]
        unfold mass Valuation.mass
        ring
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | h
        · exact ⟨ux,hc.right,hi,cash⟩
        · exact ht _ h

end AzizMackenzie.MarkedGeometry
