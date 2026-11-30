import ExtractionRestore
import ExtractionRegions

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists Set
variable {n : ℕ}

abbrev GoodTable (p : Profile n) (xs : Table n) := TableValid (profileVal p) xs ∧ Ordered (xs.map Cell.ends)

theorem Checked.shape {f : ℝ} {r : Fin n → ℝ} {bs : List (Bundle n)} {o : Outcome n}
    (h : Checked f r bs o) : bs = (match o with | .success a => a | .dispute l x r => l ++ x::r) := by
  induction h with
  | done => rfl
  | stop => rfl
  | @debit r t ts o _ _ ih => cases o <;> exact congrArg (List.cons _) ih

def PhysicalResult (p : Profile n) : PassResult n → Prop
  | .success fs tail => (∀ r ∈ fs, SoundFamily p r) ∧ GoodTable p tail
  | .dispute fs _ pre c post tail =>
    (∀ r ∈ fs, SoundFamily p r) ∧ (∀ t ∈ pre ++ c::post, GoodTable p t.table) ∧ GoodTable p tail

theorem PassPath.tables {p : Profile n} {f : ℝ} {jobs prior xs out}
    (path : PassPath p f jobs prior xs out) (old : ∀ r ∈ prior, SoundFamily p r)
    (val : GoodTable p xs) : PhysicalResult p out := by
  induction path with
  | finish => exact ⟨old,val⟩
  | more issued checked path ih =>
    apply ih _ issued.tables.tail_sound
    intro r hr
    rcases List.mem_append.mp hr with ho|new
    · exact old r ho
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨issued.count,fun t ht => ⟨(issued.tables.bundle_record t ht).2.1,
        (issued.tables.bundle_record t ht).2.2.1⟩⟩
  | @mixed j js prior xs marks bundles tail pre c after issued checked =>
    refine ⟨old,?_,issued.tables.tail_sound⟩
    intro b hb
    have eq : bundles = pre ++ c :: after := checked.shape
    have inAll : b ∈ bundles := eq.symm ▸ hb
    have recd := issued.tables.bundle_record b inAll
    exact ⟨recd.2.1,recd.2.2.1⟩

theorem disputed_tables (p : Profile n) {f : ℝ} {jobs xs saved j pre c post tail}
    (path : PassPath p f jobs [] xs (.dispute saved j pre c post tail)) (valid : GoodTable p xs) :
    GoodTable p c.table ∧ GoodTable p (returnedTable saved pre post tail) ∧
    Disjoint (area c.table) (area (returnedTable saved pre post tail)) ∧
      area c.table ∪ area (returnedTable saved pre post tail) = area xs := by
  have cust := path.custody (area xs) valid.1 (initial_custody xs)
  have places := normalized_restoration cust
  rw [opened_bags] at cust
  have noOverlap := (remove_part cust).2.2
  obtain ⟨salvaged,localParts,last⟩ := path.tables (by simp) valid
  let ls := returnsBefore saved pre ++ returnsAfter post tail
  have each {t : Table n} (ht : t ∈ ls) : GoodTable p t := by
    rcases List.mem_append.mp ht with left|right
    · rcases List.mem_append.mp left with history|current
      · obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp history
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
        exact (salvaged r hr).measured b hb
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp current
        exact localParts b (List.mem_append_left _ hb)
    · rcases List.mem_append.mp right with remaining|endPart
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp remaining
        exact localParts b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
      · obtain rfl := List.mem_singleton.mp endPart
        exact last
  refine ⟨localParts c (List.mem_append_right _ List.mem_cons_self),?_,places⟩
  rw [returnedTable,restored_flatten]
  refine ⟨PoolTables.valid p _ ?_,joined_order ls noOverlap (fun t ht => (each ht).2)⟩
  intro cell hc
  obtain ⟨t,ht,hc⟩ := List.mem_flatten.mp hc
  exact (each ht).1 cell hc
end AzizMackenzie.ExtractionMarks


