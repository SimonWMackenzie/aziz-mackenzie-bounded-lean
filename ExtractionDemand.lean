import ExtractionRegions
import ExtractionDeficient
namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget IntervalLists SuffixCut Set MeasureTheory GoLeftControl
variable {n : ℕ}

def Below (f : ℝ) (u : Fin n → ℝ) (row : AssignedStrips n) : Prop :=
  ∀ i ∈ bundleAgents row.bundles, row.job.bonus i < f*u i

theorem actual_demand {p : Profile n} {f : ℝ} (hf : 0 ≤ f) {jobs prior xs out}
    (path : PassPath p f jobs prior xs out) (U : Set ℝ) (inside : area xs ⊆ U)
    (valid : TableValid (profileVal p) xs) (ord : Ordered (xs.map Cell.ends))
    (old : ∀ r ∈ prior, Below f (fun i => (p.μ i).real U) r) :
    ∀ rows tail, out = .success rows tail → ∀ r ∈ rows, Below f (fun i => (p.μ i).real U) r := by
  induction path with
  | finish => intro rows tail eq; cases eq; exact old
  | mixed => intro rows tail eq; cases eq
  | @more j js prior xs marks bs tail out iss acc rest ih =>
    have order := iss.tables.packet_bounds iss.sorted iss.nonneg
    have subset : area tail ⊆ U := fun x h =>
      inside (order.2.1 _ (List.mem_append_right _ (List.mem_singleton_self _)) h).1
    apply ih subset iss.tables.tail_sound.1 iss.tables.tail_sound.2
    intro r hr
    rcases List.mem_append.mp hr with last|new
    · exact old r last
    · obtain rfl := List.mem_singleton.mp new
      intro i mem
      have allocated : (bundleAgents bs).Perm (requesters f j xs) := iss.tables.names_eq ▸ iss.names
      have asks := ((requester_iff f j xs i).mp (allocated.mem_iff.mp mem)).2
      letI := p.finite i
      have weak := (value_area p i xs valid ord).le.trans (measureReal_mono inside)
      exact asks.trans_le (mul_le_mul_of_nonneg_left weak hf)

theorem selection_deficient {N : ℕ} {J : Type*} {rows : List (AssignedStrips n)}
    (names : J ↪ Fin N) (one : J) (order : Fin n → List (Fin n)) (base : Bases N n)
    (same : ∀ j k, bundleAgents (recorded (names j).val k rows) = order k)
    (complete : rows.map AssignedStrips.job = familyJobs base) {f : ℝ} {u : Fin n → ℝ}
    (request : ∀ r ∈ rows, Below f u r) (noOwner : ∀ k, k ∉ order k) (nodup : ∀ k, (order k).Nodup)
    (hn : 3 ≤ n) (c a : Fin n) (different : a ≠ c) (old : ℝ) (pos : 0 < u c) (shrunk : u c ≤ old)
    (whole : amount c (base (names one) a) = amount c (base (names one) c))
    (partition : old + ∑ k, amount c (base (names one) k) = (n:ℝ)*amount c (base (names one) c))
    (scale : ((n:ℝ)-2)*f < 1) : ∃ k, (order k).length < n-1 := by
  apply deficient_from_core hn c a different (fun k => amount c (base (names one) k)) old (u c) f
    pos shrunk whole partition scale order noOwner nodup
  intro k mem
  exact request _ (lookup_family base rows complete (names one) k) c ((same one k).symm ▸ mem)

end AzizMackenzie.ExtractionMarks

