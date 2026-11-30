import ExtractionFacts
import Isomorphic

namespace AzizMackenzie.ExtractionMarks
open Target Physical PhysicalTarget SuffixCut IntervalLists Set
variable {n N : ℕ}

/-- A snapshot retains the measured Core allocation for every original holder. -/
abbrev Bases (N n : ℕ) := Fin N → Fin n → Table n

def familyJob (base : Bases N n) (j : Fin N) (k : Fin n) : Job n :=
  ⟨j.val,k,fun i => amount i (base j i) - amount i (base j k)⟩

def familyJobs (base : Bases N n) : List (Job n) :=
  (List.finRange N).flatMap fun j => (List.finRange n).map (familyJob base j)

theorem familyJobs_length (base : Bases N n) : (familyJobs base).length = N*n := by
  simp [familyJobs,List.length_flatMap]

theorem familyJob_mem (base : Bases N n) (j : Fin N) (k : Fin n) :
    familyJob base j k ∈ familyJobs base := by
  simp [familyJobs,List.mem_flatMap]

def key (j : Job n) := (j.snapshot,j.owner)

/-- The lookup uses only the integer snapshot ID and the original holder. -/
def recorded (j : ℕ) (k : Fin n) : List (AssignedStrips n) → List (Bundle n)
  | [] => []
  | r::rows => if key r.job = (j,k) then r.bundles else recorded j k rows

theorem recorded_mem {rows : List (AssignedStrips n)} {j : ℕ} {k : Fin n}
    (present : ∃ row ∈ rows, key row.job = (j,k)) :
    ∃ row ∈ rows, key row.job = (j,k) ∧ recorded j k rows = row.bundles := by
  induction rows with
  | nil => simp at present
  | cons r rows ih =>
    by_cases hit : key r.job = (j,k)
    · exact ⟨r,List.mem_cons_self,hit,by simp [recorded,hit]⟩
    · obtain ⟨a,ha,ea⟩ := present
      have inTail : a ∈ rows := (List.mem_cons.mp ha).resolve_left (fun eq => hit (eq ▸ ea))
      obtain ⟨r',hr',key',val'⟩ := ih ⟨a,inTail,ea⟩
      exact ⟨r',List.mem_cons_of_mem _ hr',key',by simp [recorded,hit,val']⟩

theorem correct_job (base : Bases N n) (j : Fin N) (k : Fin n) {job : Job n}
    (present : job ∈ familyJobs base) (same : key job = (j.val,k)) : job = familyJob base j k := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp present
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  obtain rfl : a = j := Fin.ext (congrArg Prod.fst same)
  obtain rfl : b = k := congrArg Prod.snd same
  rfl

theorem lookup_family (base : Bases N n) (rows : List (AssignedStrips n))
    (complete : rows.map AssignedStrips.job = familyJobs base) (j : Fin N) (k : Fin n) :
    (⟨familyJob base j k,recorded j.val k rows⟩ : AssignedStrips n) ∈ rows := by
  have mem := familyJob_mem base j k
  rw [←complete] at mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  obtain ⟨a,ha,tag,lookup⟩ := recorded_mem (j:=j.val) (k:=k) (rows:=rows) ⟨r,hr,congrArg key eq⟩
  have ja := List.mem_map_of_mem (f:=AssignedStrips.job) ha
  rw [complete] at ja
  have correct := correct_job base j k ja tag
  cases a with
  | mk jb bs => simp_all

structure SoundFamily (p : Profile n) (row : AssignedStrips n) : Prop where
  count : row.bundles.length ≤ n-1
  measured : ∀ t ∈ row.bundles, TableValid (profileVal p) t.table ∧ Ordered (t.table.map Cell.ends)

theorem families_sound {p : Profile n} {f : ℝ} {jobs prior xs out}
    (path : PassPath p f jobs prior xs out) (old : ∀ r ∈ prior, SoundFamily p r) :
    ∀ rows tail, out = .success rows tail → ∀ r ∈ rows, SoundFamily p r := by
  induction path with
  | finish => intro rows tail eq; cases eq; exact old
  | mixed => intro rows tail eq; cases eq
  | more iss acc next ih =>
    apply ih
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact old r h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨iss.count,fun t ht => ⟨(iss.tables.bundle_record t ht).2.1,(iss.tables.bundle_record t ht).2.2.1⟩⟩

def familyOrders (rows : List (AssignedStrips n)) (j : Fin N) : Isomorphic.Orders n :=
  fun k => bundleAgents (recorded j.val k rows)

/-- Apply the isomorphism count to the reported physical execution itself. -/
theorem isomorphic_success {p : Profile n} {f : ℝ} (hn : 5 ≤ n)
    (base : Bases (MainBounds.snapshots n) n) {xs rows tail}
    (path : PassPath p f (familyJobs base) [] xs (.success rows tail)) :
    ∃ pool : Finset (Fin (MainBounds.snapshots n)), pool.card = n^(n^n) ∧
      ∀ j ∈ pool, ∀ h ∈ pool, familyOrders rows j = familyOrders rows h := by
  have complete : rows.map AssignedStrips.job = familyJobs base := finished_jobs path rows tail rfl
  have closed := families_sound path (by simp) rows tail rfl
  apply Isomorphic.claim_three n hn
  intro j k
  have h := (closed _ (lookup_family base rows complete j k)).count
  simpa [familyOrders,bundleAgents] using h

end AzizMackenzie.ExtractionMarks

