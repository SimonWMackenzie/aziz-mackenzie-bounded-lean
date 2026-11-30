import ExtractionRegions
import GoLeftTables
namespace AzizMackenzie.ExtractionMarks
open GoLeftPhysical Target Physical PhysicalTarget SuffixCut IntervalLists Set
variable {n N : ℕ} {J : Type*}

structure BaseFacts (p : Profile n) (base : Bases N n) (U : Set ℝ) : Prop where
  valid : ∀ j k, TableValid (profileVal p) (base j k)
  ordered : ∀ j k, Ordered ((base j k).map Cell.ends)
  envy : ∀ j i k, amount i (base j k) ≤ amount i (base j i)
  apart : ∀ j k t l, (j,k) ≠ (t,l) → Disjoint (area (base j k)) (area (base t l))
  residue : ∀ j k, Disjoint (area (base j k)) U

/-- The working rows have common named extraction orders. Rows outside the
selected set retain their original distinct integer names. -/
structure Selection (J : Type*) (N n : ℕ) (rows : List (AssignedStrips n)) where
  name : J ↪ Fin N
  order : Fin n → List (Fin n)
  same : ∀ j k, bundleAgents (recorded (name j).val k rows) = order k

namespace Selection
variable {rows : List (AssignedStrips n)} (s : Selection J N n rows)
def row (base : Bases N n) (j : J) (k : Fin n) : AssignedStrips n :=
  ⟨familyJob base (s.name j) k,recorded (s.name j).val k rows⟩

def tables (base : Bases N n) : Tables J n :=
  ⟨fun j => base (s.name j),fun j k => tablesAt (recorded (s.name j).val k rows)⟩

theorem row_mem (base : Bases N n) (done : rows.map AssignedStrips.job = familyJobs base)
    (j : J) (k : Fin n) : s.row base j k ∈ rows := lookup_family base rows done _ _

theorem separate_key (base : Bases N n) {j t : J} {k l : Fin n} (ne : (j,k) ≠ (t,l)) :
    s.row base j k ≠ s.row base t l := by
  intro eq
  have e : s.name j = s.name t := Fin.ext (congrArg (fun r : AssignedStrips n => r.job.snapshot) eq)
  exact ne (Prod.ext (s.name.injective e) (congrArg (fun r : AssignedStrips n => r.job.owner) eq))

variable (base : Bases N n) {p : Profile n} {U : Set ℝ} {f : ℝ} {u : Fin n → ℝ} {tail : Table n}
    (bf : BaseFacts p base U) (done : rows.map AssignedStrips.job = familyJobs base)
    (fact : ∀ r ∈ rows, RowFacts p f u r) (cust : Custody U (booked rows ++ [area tail]))

def physical (one : J) : Snapshots J (Fin n) ℝ where
  base := fun j k => area (base (s.name j) k)
  strip := fun j k => atIndex (recorded (s.name j).val k rows)
  extractors := s.order
  no_owner := fun k => by
    rw [←s.same one k]
    exact (fact _ (s.row_mem base done one k)).no_owner
  distinct := fun k => by
    rw [←s.same one k]
    exact (fact _ (s.row_mem base done one k)).unique
  base_meas := fun j k => area_meas _
  strip_meas := fun j k b => (at_geometry _ _ ▸ area_meas (tablesAt (recorded (s.name j).val k rows) b))
  strips_disjoint := fun j k => cust.strips_separate (s.row_mem base done j k)
  before_extraction := fun j k b => (bf.residue (s.name j) k).mono_right
    (cust.strips_within (s.row_mem base done j k) b)

variable (one : J)
abbrev snap := s.physical base bf done fact cust one

theorem separated : SeparatedRows (s.snap base bf done fact cust one) := by
  intro j k t l ne
  have keyDiff : (s.name j,k) ≠ (s.name t,l) := fun eq =>
    ne (Prod.ext (s.name.injective (congrArg Prod.fst eq)) (congrArg (fun x : Fin N × Fin n => x.2) eq))
  have bc := bf.apart _ _ _ _ keyDiff
  have rj := s.row_mem base done j k
  have rt := s.row_mem base done t l
  apply disjoint_left.mpr
  rintro z (bz|pz) (bz'|pz')
  · exact bc.notMem_of_mem_left bz bz'
  · obtain ⟨b,_,hb⟩ := (mem_prefix _ _ _).mp pz'
    exact (bf.residue _ _).notMem_of_mem_left bz (cust.strips_within rt b hb)
  · obtain ⟨a,_,ha⟩ := (mem_prefix _ _ _).mp pz
    exact (bf.residue _ _).notMem_of_mem_left bz' (cust.strips_within rj a ha)
  · obtain ⟨a,_,ha⟩ := (mem_prefix _ _ _).mp pz
    obtain ⟨b,_,hb⟩ := (mem_prefix _ _ _).mp pz'
    exact (cust.families_separate rj rt (s.separate_key base ne) a b).notMem_of_mem_left ha hb

theorem corresponds [DecidableEq J] (sound : ∀ r ∈ rows, SoundFamily p r) :
    Corresponds (s.tables base) (s.snap base bf done fact cust one) p where
  base_valid := fun j k => bf.valid (s.name j) k
  strip_valid := fun j k g => (at_sound (sound _ (s.row_mem base done j k)) g).1
  base_order := fun j k => bf.ordered (s.name j) k
  strip_order := fun j k g => (at_sound (sound _ (s.row_mem base done j k)) g).2
  base_region := fun _ _ => rfl
  strip_region := fun _ _ _ => at_geometry _ _

noncomputable def measured (sound : ∀ r ∈ rows, SoundFamily p r) (fu : ∀ i, 0 ≤ f*u i)
    (slack : (n:ℝ)*f ≤ Real.sqrt f) (nonneg : ∀ i, 0 ≤ u i) :
    (s.snap base bf done fact cust one).Measured p.μ := by
  let h := s.snap base bf done fact cust one
  have value (i : Fin n) (j : J) (k : Fin n) : amount i (base (s.name j) k) = (p.μ i).real (h.base j k) :=
    value_area p i _ (bf.valid _ _) (bf.ordered _ _)
  refine ⟨fun i j k => (value i j k).symm.le.trans ((bf.envy _ _ _).trans (value i j i).le),?_,
    fun i => f*u i,?_,?_⟩
  · intro i j k mark
    have row := fact _ (s.row_mem base done j k)
    have mem : i ∈ bundleAgents (recorded (s.name j).val k rows) := (s.same j k).symm ▸ mark
    have ne : i ≠ k := fun eq => row.no_owner (eq ▸ mem)
    change (p.μ i).real (stripPrefix _ (if i = k then 0 else (s.order k).idxOf i + 1)) = _
    rw [if_neg ne,←s.same j k,←value,←value]
    exact row.paid i mem
  · intro i j k b hb
    have row := fact _ (s.row_mem base done j k)
    have len : (recorded (s.name j).val k rows).length = (s.order k).length := by
      simpa [bundleAgents] using congrArg List.length (s.same j k)
    have ib : b < (recorded (s.name j).val k rows).length := len.symm ▸ hb
    have small := row.small _ (List.getElem_mem ib) i
    change (p.μ i).real (atIndex _ b) ≤ _
    simpa [atIndex,List.getElem?_eq_getElem ib] using small.le
  · intro i j k diff absent
    have row := fact _ (s.row_mem base done j k)
    change i ∉ s.order k at absent
    have away : i ∉ bundleAgents (recorded (s.name j).val k rows) := fun mem => absent ((s.same j k) ▸ mem)
    have large := row.large i diff away
    have len : (s.order k).length ≤ n := by
      rw [←s.same j k]
      simpa only [bundleAgents,List.length_map] using
        ((sound _ (s.row_mem base done j k)).count.trans (Nat.sub_le n 1))
    have cap := mul_le_mul_of_nonneg_right (show ((s.order k).length:ℝ) ≤ n by exact_mod_cast len) (fu i)
    rw [←value,←value]
    exact cap.trans (by rw [←mul_assoc]; exact (mul_le_mul_of_nonneg_right slack (nonneg i)).trans large)
end Selection
end AzizMackenzie.ExtractionMarks


