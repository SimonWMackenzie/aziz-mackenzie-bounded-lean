import ResidueLift

/-! Physical outputs of recursive calls. Embedding a child's labels into the
parent and concatenating its actual cell lists asks no Robertson--Webb query.
The set-valued division and envy-free properties therefore apply directly to
the allocation returned by the parent program. -/
namespace AzizMackenzie.ResidueLift
open Set MeasureTheory Target Main

abbrev holdings {n : ℕ} (a : Allocation n) : Fin n → Set ℝ := fun i => piece (a i)

def join {n : ℕ} (a b : Allocation n) : Allocation n := fun i => a i ++ b i

private theorem cells_append (a b : List Cell) : piece (a++b) = piece a ∪ piece b := by
  induction a with
  | nil => simp [piece]
  | cons h t ih => simp [piece,ih,union_assoc]

theorem holdings_join {n : ℕ} (a b : Allocation n) :
    holdings (join a b) = combine (holdings a) (holdings b) := by
  funext i
  exact cells_append _ _

noncomputable def embed {n m : ℕ} (who : Fin m ↪ Fin n) (a : Allocation m) :
    Allocation n := fun i => if h : ∃ j, who j = i then a h.choose else []

@[simp] theorem embed_mem {n m} (who : Fin m ↪ Fin n) (a : Allocation m) (i : Fin m) :
    embed who a (who i) = a i := by
  unfold embed
  split
  next h => rw [who.injective h.choose_spec]
  next h => exact (h ⟨i,rfl⟩).elim

theorem embed_absent {n m} (who : Fin m ↪ Fin n) (a : Allocation m) {i : Fin n}
    (h : i ∉ range who) : embed who a i = [] := by
  unfold embed
  exact dif_neg (show ¬ ∃ j, who j = i from h)

theorem embed_division {n m} (who : Fin m ↪ Fin n) (a : Allocation m) {R : Set ℝ}
    (d : Division R (holdings a)) : Division R (holdings (embed who a)) := by
  refine ⟨fun _ => measurable_piece _,?_,?_⟩
  · intro i j ij
    by_cases hi : i ∈ range who
    · obtain ⟨u,rfl⟩ := hi
      by_cases hj : j ∈ range who
      · obtain ⟨v,rfl⟩ := hj
        simpa only [holdings,embed_mem] using d.disjoint u v (fun e => ij (congrArg who e))
      · simp only [holdings,embed_absent who a hj,piece,disjoint_empty]
    · simp only [holdings,embed_absent who a hi,piece,empty_disjoint]
  · rw [← d.covers]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : i ∈ range who
      · obtain ⟨u,rfl⟩ := h
        exact ⟨u, by simpa only [holdings,embed_mem] using hi⟩
      · have bad : z ∈ (∅ : Set ℝ) := by simpa only [holdings,embed_absent who a h,piece] using hi
        exact bad.elim
    · rintro ⟨i,hi⟩
      exact ⟨who i,by simpa only [holdings,embed_mem] using hi⟩

theorem embed_preference {n m} (v : Profile n) (who : Fin m ↪ Fin n)
    (a : Allocation m) (h : EnvyFree (fun i => v.μ (who i)) (holdings a))
    {i j : Fin n} (hi : i ∈ range who) (hj : j ∈ range who) :
    (v.μ i).real (holdings (embed who a) j) ≤ (v.μ i).real (holdings (embed who a) i) := by
  obtain ⟨u,rfl⟩ := hi
  obtain ⟨w,rfl⟩ := hj
  simpa only [holdings,embed_mem] using h u w

theorem join_fair {n} (v : Profile n) (a b : Allocation n) {C R : Set ℝ}
    (ha : Division C (holdings a)) (hb : Division R (holdings b)) (sep : Disjoint C R)
    (ea : EnvyFree v.μ (holdings a)) (eb : EnvyFree v.μ (holdings b)) :
    Division (C ∪ R) (holdings (join a b)) ∧ EnvyFree v.μ (holdings (join a b)) := by
  letI (i : Fin n) := v.finite i
  rw [holdings_join]
  exact finish_envy_free v.μ ha hb sep ea eb

theorem join_dominance {n m} (v : Profile n) (who : Fin m ↪ Fin n)
    (old : Allocation n) (child : Allocation m) {C R : Set ℝ}
    (hp : Division C (holdings old)) (hc : Division R (holdings child)) (sep : Disjoint C R)
    (ef : EnvyFree v.μ (holdings old))
    (ec : EnvyFree (fun i => v.μ (who i)) (holdings child))
    (dom : ∀ i, i ∉ range who → ∀ j ∈ range who,
      (v.μ i).real (holdings old j) + (v.μ i).real R ≤ (v.μ i).real (holdings old i)) :
    Division (C ∪ R) (holdings (join old (embed who child))) ∧
      EnvyFree v.μ (holdings (join old (embed who child))) := by
  letI (i : Fin n) := v.finite i
  rw [holdings_join]
  apply finish_dominance v.μ hp (embed_division who child hc) sep (range who) ef _ _ dom
  · intro i hi
    rw [holdings,embed_absent who child hi]
    rfl
  · intro i hi j hj
    exact embed_preference v who child ec hi hj

theorem join_discrepancy {n m l} (v : Profile n) (highGroup : Fin m ↪ Fin n)
    (lowGroup : Fin l ↪ Fin n) (groups : range lowGroup = (range highGroup)ᶜ)
    (highOut : Allocation m) (lowOut : Allocation l) {E R : Set ℝ}
    (he : Division E (holdings highOut)) (hr : Division R (holdings lowOut)) (sep : Disjoint E R)
    (ee : EnvyFree (fun i => v.μ (highGroup i)) (holdings highOut))
    (er : EnvyFree (fun i => v.μ (lowGroup i)) (holdings lowOut))
    (high : ∀ i ∈ range highGroup, (n : ℝ)*(v.μ i).real R ≤ (v.μ i).real E)
    (low : ∀ i, i ∉ range highGroup → (n : ℝ)*(v.μ i).real E ≤ (v.μ i).real R) :
    Division (E ∪ R) (holdings (join (embed highGroup highOut) (embed lowGroup lowOut))) ∧
      EnvyFree v.μ (holdings (join (embed highGroup highOut) (embed lowGroup lowOut))) := by
  letI (i : Fin n) := v.finite i
  rw [holdings_join]
  apply finish_discrepancy v.μ (embed_division _ _ he) (embed_division _ _ hr) sep (range highGroup)
  · intro i hi
    rw [holdings,embed_absent highGroup highOut hi]
    rfl
  · intro i hi
    have out : i ∉ range lowGroup := by rw [groups]; exact fun h => h hi
    rw [holdings,embed_absent lowGroup lowOut out]
    rfl
  · intro i hi j hj
    exact embed_preference v highGroup highOut ee hi hj
  · intro i hi j hj
    apply embed_preference v lowGroup lowOut er <;> rwa [groups]
  · simpa using high
  · simpa using low

theorem done_on_cake {n k} (v : Profile n) (a : Allocation n) (d : Division cake (holdings a))
    (ef : EnvyFree v.μ (holdings a)) : Verified v (Program.done (k := k) a) :=
  ⟨d.covers,d.disjoint,ef⟩

end AzizMackenzie.ResidueLift

