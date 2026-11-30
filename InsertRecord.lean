import RecordState

/-! A fresh trim uses its next unused identity. Revisiting an older chain
retains its entries and their physical endpoints and symbolic scores. -/
namespace AzizMackenzie.Records

variable {A K : Type} {d : ℕ} [DecidableEq K]

/-- Place a fresh record between the indicated consecutive positions.
All other chains, endpoints, and existing values are carried forward. -/
def insert (s : State A K d) (k : K) (pre : List ℕ) (u l : ℕ)
    (post : List ℕ) (x : ℝ) (Q : A → Value d) : State A K d where
  next := s.next + 1
  chain j := if j = k then pre ++ u :: s.next :: l :: post else s.chain j
  endpoint r := if r = s.next then x else s.endpoint r
  score a r := if r = s.next then Q a else s.score a r

variable {s : State A K d} {k : K} {pre post : List ℕ} {u l : ℕ}
    {x : ℝ} {Q : A → Value d} {phys : K → A → ℝ → ℝ}

@[simp] theorem insert_score_new (a : A) :
    (insert s k pre u l post x Q).score a s.next = Q a := by simp [insert]

@[simp] theorem insert_endpoint_new :
    (insert s k pre u l post x Q).endpoint s.next = x := by simp [insert]

theorem insert_score_old (a : A) {r : ℕ} (hr : r < s.next) :
    (insert s k pre u l post x Q).score a r = s.score a r := by
  simp [insert, ne_of_lt hr]

theorem insert_endpoint_old {r : ℕ} (hr : r < s.next) :
    (insert s k pre u l post x Q).endpoint r = s.endpoint r := by
  simp [insert, ne_of_lt hr]

@[simp] theorem insert_chain_here :
    (insert s k pre u l post x Q).chain k = pre ++ u :: s.next :: l :: post := by
  simp [insert]

theorem insert_chain_else {j : K} (hj : j ≠ k) :
    (insert s k pre u l post x Q).chain j = s.chain j := by simp [insert, hj]

/-- Membership on the affected chain differs precisely by the fresh ID. -/
theorem mem_inserted {r : ℕ} (hs : s.chain k = pre ++ u :: l :: post) :
    r ∈ (insert s k pre u l post x Q).chain k ↔ r = s.next ∨ r ∈ s.chain k := by
  rw [insert_chain_here, hs]
  simp only [List.mem_append, List.mem_cons]
  tauto

/-- Inserting an exact mark modifies neither the physical realization of an
older entry nor the common ordering on any label. -/
theorem valid_insert (h : Valid s phys) (hs : s.chain k = pre ++ u :: l :: post)
    (hux : s.endpoint u ≤ x) (hxl : x ≤ s.endpoint l)
    (hu : ∀ a, Q a < s.score a u) (hl : ∀ a, s.score a l < Q a)
    (hq : ∀ a, (ofLex (Q a)).1 = phys k a x) :
    Valid (insert s k pre u l post x Q) phys := by
  let z := insert s k pre u l post x Q
  have oldOrder (j : K) : (s.chain j).Pairwise z.Before := by
    apply List.Pairwise.imp_of_mem _ (h.sorted j)
    intro a b ha hb hab
    change z.endpoint a ≤ z.endpoint b ∧ ∀ i, z.score i b < z.score i a
    have hab' : s.endpoint a ≤ s.endpoint b ∧ ∀ i, s.score i b < s.score i a := hab
    simpa only [z, insert_endpoint_old (h.fresh j a ha),
      insert_endpoint_old (h.fresh j b hb), insert_score_old _ (h.fresh j a ha),
      insert_score_old _ (h.fresh j b hb)] using hab'
  have hmemU : u ∈ s.chain k := by rw [hs]; simp
  have hmemL : l ∈ s.chain k := by rw [hs]; simp
  have U : z.Before u s.next := by
    change z.endpoint u ≤ z.endpoint s.next ∧ ∀ i, z.score i s.next < z.score i u
    simpa only [z, insert_endpoint_new, insert_score_new, insert_endpoint_old (h.fresh k u hmemU),
      insert_score_old _ (h.fresh k u hmemU)] using And.intro hux hu
  have L : z.Before s.next l := by
    change z.endpoint s.next ≤ z.endpoint l ∧ ∀ i, z.score i l < z.score i s.next
    simpa only [z, insert_endpoint_new, insert_score_new, insert_endpoint_old (h.fresh k l hmemL),
      insert_score_old _ (h.fresh k l hmemL)] using And.intro hxl hl
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = k
    · subst j
      rw [insert_chain_here]
      exact Trimming.insert_between z.Before
        (fun ⟨ha, h₁⟩ ⟨hb, h₂⟩ => ⟨ha.trans hb, fun a => (h₂ a).trans (h₁ a)⟩)
        pre post u s.next l (hs ▸ oldOrder k) U L
    · rw [insert_chain_else hj]
      exact oldOrder j
  · intro j r hr
    change r < s.next + 1
    by_cases hj : j = k
    · subst j
      rcases (mem_inserted hs).1 hr with rfl | hold
      · omega
      · exact Nat.lt_succ_of_lt (h.fresh k r hold)
    · rw [insert_chain_else hj] at hr
      exact Nat.lt_succ_of_lt (h.fresh j r hr)
  · intro j r hr a
    have old {j : K} (hm : r ∈ s.chain j) :
        (ofLex ((insert s k pre u l post x Q).score a r)).1 =
          phys j a ((insert s k pre u l post x Q).endpoint r) := by
      rw [insert_score_old a (h.fresh j r hm), insert_endpoint_old (h.fresh j r hm)]
      exact h.realizes j r hm a
    by_cases hj : j = k
    · subst j
      rcases (mem_inserted hs).1 hr with rfl | hm
      · simpa only [insert_score_new, insert_endpoint_new] using hq a
      · exact old hm
    · rw [insert_chain_else hj] at hr
      exact old hr

end AzizMackenzie.Records
