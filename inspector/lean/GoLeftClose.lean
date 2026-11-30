import GoLeftFreeState
import GoLeftFinal
namespace AzizMackenzie.GoLeftPhysical
open Set MeasureTheory
variable {J : Type*} [DecidableEq J] {n : ℕ} {s : Snapshots J (Fin n) ℝ}
variable (x : Holdings J (Fin n) ℝ) (holder : Equiv.Perm (Fin n))
variable (bound : ∀ i, s.rank (holder i) i ≤ (s.extractors (holder i)).length)

def loose := pool x.live (fun j => ⋃ k, s.returned j k (s.rank k (holder.symm k)))

theorem loose_inside : loose (s:=s) x holder ⊆ pool x.live (rowLand s) := by
  intro z member
  obtain ⟨j,hj,inside⟩ := (mem_pool ..).mp member
  obtain ⟨k,hk⟩ := mem_iUnion.mp inside
  exact (mem_pool ..).mpr ⟨j,hj,land_in_row s j k (Or.inr hk.1)⟩

include bound in
theorem split_final_rows (z : ℝ) :
    z ∈ pool x.live (rowLand s) ↔ z ∈ loose (s:=s) x holder ∨
      ∃ i, z ∈ pool x.live (award s holder i) := by
  constructor
  · intro hz
    obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    let i := holder.symm k
    have b : s.rank k i ≤ (s.extractors k).length := by simpa [i] using bound i
    rw [land,←(s.freeze_partition j k (s.rank k i) b).2] at hk
    rcases hk with held|refunded
    · exact Or.inr ⟨i,(mem_pool ..).mpr ⟨j,hj,by simpa [i,award] using held⟩⟩
    · exact Or.inl ((mem_pool ..).mpr ⟨j,hj,mem_iUnion.mpr ⟨k,refunded⟩⟩)
  · rintro (refund|⟨i,kept⟩)
    · exact loose_inside x holder refund
    · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp kept
      exact (mem_pool ..).mpr ⟨j,hj,land_in_row s j _ (released_within s j _ (bound i) hz)⟩

include bound in
theorem final_apart (apart : SeparatedRows s) (outside : BankOutside s x)
    (oldSep : Pairwise (fun i a => Disjoint (x.bank i) (x.bank a))) :
    Pairwise (fun i a => Disjoint (finalBank (s:=s) x holder i) (finalBank (s:=s) x holder a)) := by
  intro i a ne
  have inner (k : Fin n) (j : J) : award s holder k j ⊆ rowLand s j :=
    (released_within s j _ (bound k)).trans (land_in_row s j _)
  apply disjoint_left.mpr
  rintro z (old|award) (other|prize)
  · exact (oldSep ne).notMem_of_mem_left old other
  · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp prize
    exact (outside _ _ hj).notMem_of_mem_left old (inner _ _ hz)
  · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp award
    exact (outside _ _ hj).notMem_of_mem_left other (inner _ _ hz)
  · obtain ⟨j,_,hz⟩ := (mem_pool ..).mp award
    obtain ⟨l,_,hz'⟩ := (mem_pool ..).mp prize
    have diff : (j,holder i) ≠ (l,holder a) := fun eq => ne (holder.injective (congrArg Prod.snd eq))
    exact (apart j _ l _ diff).notMem_of_mem_left (released_within s j _ (bound i) hz)
      (released_within s l _ (bound a) hz')

include bound in
theorem no_refund (apart : SeparatedRows s) (outside : BankOutside s x) {U free : Set ℝ}
    (inv : Inventory s U free x) (i : Fin n) :
    Disjoint (finalBank (s:=s) x holder i) (free ∪ loose (s:=s) x holder) := by
  apply disjoint_left.mpr
  rintro z (old|earned) (fr|ret)
  · exact (inv.bank_free i).notMem_of_mem_left old fr
  · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp (loose_inside x holder ret)
    exact (outside i j hj).notMem_of_mem_left old hz
  · obtain ⟨j,hj,hz⟩ := (mem_pool ..).mp earned
    exact (inv.active_free j hj).notMem_of_mem_left (land_in_row s j _ (released_within s j _ (bound i) hz)) fr
  · obtain ⟨j,_,hz⟩ := (mem_pool ..).mp earned
    obtain ⟨l,_,hz'⟩ := (mem_pool ..).mp ret
    obtain ⟨k,refund⟩ := mem_iUnion.mp hz'
    by_cases eq : (j,holder i) = (l,k)
    · have jl : j = l := congrArg Prod.fst eq
      have ki : k = holder i := (congrArg Prod.snd eq).symm
      subst l
      subst k
      have block := (s.freeze_partition j (holder i) (s.rank (holder i) i) (bound i)).1
      exact block.notMem_of_mem_left hz (by simpa using refund)
    · exact (apart j _ l _ eq).notMem_of_mem_left (released_within s j _ (bound i) hz) (Or.inr refund.1)

include bound in
theorem final_division (apart : SeparatedRows s) (outside : BankOutside s x)
    (oldSep : Pairwise (fun i a => Disjoint (x.bank i) (x.bank a)))
    (meas : ∀ i, MeasurableSet (x.bank i)) {U free : Set ℝ} (inv : Inventory s U free x) :
    Main.Division (U \ (free ∪ loose (s:=s) x holder)) (finalBank (s:=s) x holder) := by
  refine ⟨fun i => (meas i).union (Finset.measurableSet_biUnion _ (fun j _ =>
    (s.base_meas j _).union (prefix_measurable (s.strip_meas j _) _))),final_apart x holder bound apart outside oldSep,?_⟩
  ext z
  have cover := inv.covered z
  rw [split_final_rows x holder bound] at cover
  have all : z ∈ U ↔ z ∈ free ∪ loose (s:=s) x holder ∨ ∃ i, z ∈ finalBank (s:=s) x holder i := by
    rw [cover]; simp only [finalBank,mem_union]; aesop
  rw [mem_iUnion,mem_diff,all]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨Or.inr ⟨i,hi⟩,(no_refund x holder bound apart outside inv i).notMem_of_mem_left hi⟩
  · rintro ⟨h1,h2⟩
    exact h1.resolve_left h2

end AzizMackenzie.GoLeftPhysical

