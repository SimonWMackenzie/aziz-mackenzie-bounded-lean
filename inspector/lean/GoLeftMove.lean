import GoLeftPhysical
import GoLeftPool
import GoLeftChoose

/-! A physical GoLeft transaction fixes one common discard plan, one
allocation of families and one recursive division of the payment pool.
These choices produce the reserve transition simultaneously for every
observer and comparator. -/
noncomputable section
open MeasureTheory
namespace AzizMackenzie.GoLeftPhysical
variable {J A X : Type*} [DecidableEq J] [DecidableEq A] [Fintype A] [MeasurableSpace X]
open Snapshots GoLeftReserve

structure Holdings (J A X : Type*) where
  live : Finset J
  depth : A → ℕ
  bank : A → Set X

def Holdings.account (μ : Measure X) (i a : A) (x : Holdings J A X) : TableState J A :=
  ⟨x.live, x.depth, μ.real (x.bank i) - μ.real (x.bank a)⟩

variable (s : Snapshots J A X) (μ : A → Measure X) [∀ i, IsFiniteMeasure (μ i)]

def remaining (x : Holdings J A X) (k : A) (i : A) (j : J) :=
  (μ i).real (s.base j i) - (μ i).real (s.base j k) -
    (μ i).real (stripPrefix (s.strip j k) (x.depth k))
def newStrip (x : Holdings J A X) (k : A) (i : A) (j : J) := (μ i).real (s.strip j k (x.depth k))
def award (holderLabel : A ≃ A) (i : A) (j : J) :=
  s.held j (holderLabel i) (s.rank (holderLabel i) i)

structure PhysicalMove (s : Snapshots J A X) (μ : A → Measure X) (x : Holdings J A X) where
  k : A
  available : x.depth k + 1 ≤ (s.extractors k).length
  first : List A
  second : List A
  firstTurn : ∀ i, x.depth k < s.rank k i → i ∈ first
  secondTurn : ∀ i, s.rank k i ≤ x.depth k → i ∈ second
  enoughAgents : x.depth k + 1 ≤ Fintype.card A
  plan : RoundPlan x.live first second (remaining s μ x k) (newStrip s μ x k)
      (Fintype.card A) (x.depth k + 1)
  holderLabel : A ≃ A
  released : ∀ i, s.rank (holderLabel i) i ≤ x.depth (holderLabel i)
  depth_bound : ∀ z, x.depth z ≤ (s.extractors z).length
  chosenHolder : ∀ i, s.rank k i = x.depth k → holderLabel i = k
  share : Fin (x.depth k + 1) → Set X
  member : Fin (x.depth k + 1) → A
  member_rank : ∀ i (h : s.rank k i < x.depth k + 1), member ⟨s.rank k i,h⟩ = i
  pool_separate : (plan.secondSet : Set J).PairwiseDisjoint (fun j => s.strip j k (x.depth k))
  division : Main.Division (pool plan.secondSet (fun j => s.strip j k (x.depth k))) share
  envy : Main.EnvyFree (fun p => μ (member p)) share
  deposits : ∀ i, Deposit (plan.firstSet ∪ plan.secondSet) (x.bank i)
    (award s holderLabel i) (paidSet share (s.rank k i))

namespace PhysicalMove
variable {s μ} {x : Holdings J A X} (m : PhysicalMove s μ x)

def finish : Holdings J A X :=
  ⟨m.plan.stageTwo.keep, fun z => if z = m.k then x.depth z + 1 else x.depth z,
    fun i => afterDeposit (m.plan.firstSet ∪ m.plan.secondSet) (x.bank i)
      (award s m.holderLabel i) (paidSet m.share (s.rank m.k i))⟩

theorem strip_delta (i : A) (j : J) :
    (μ i).real (stripPrefix (s.strip j m.k) (x.depth m.k+1)) -
        (μ i).real (stripPrefix (s.strip j m.k) (x.depth m.k)) = newStrip s μ x m.k i j := by
  rw [stripPrefix, measureReal_union (prefix_disjoint_next (s.strips_disjoint j m.k) _) (s.strip_meas j m.k _)]
  unfold newStrip
  ring

/-- The monetary transition needed by GoLeft is generated from the physical
snapshot, holder, discard and child-division data. Neither the numerical
settlement nor a solvency inequality is an input. -/
def toTableMove (h : s.Measured μ) (i a : A) :
    TableMove (s.table h i a) (x.account (μ i) i a) (m.finish.account (μ i) i a) := by
  classical
  let p := m.plan
  let g := x.depth m.k
  let rank := s.rank m.k
  let pick₁ := if g < rank i then p.stageOne.picks i else ∅
  let pick₂ := if rank i ≤ g then p.stageTwo.picks i else ∅
  let gain := fun j => (μ i).real (award s m.holderLabel i j) - (μ i).real (award s m.holderLabel a j)
  have secondQuota (hi : rank i ≤ g) :
      (g+1)*p.stageTwo.keep.card ≤ (p.stageTwo.picks i).card := by
    have q := (p.phaseTwo_witness (m.secondTurn i hi)).2.1
    exact Nat.le_trans (Nat.mul_le_mul_right _ m.enoughAgents) q.le
  refine {
    label := m.k
    active := Finset.mem_univ _
    available := m.available
    nextDepth := fun _ => rfl
    firstSet := p.firstSet
    secondSet := p.secondSet
    partition := p.partition
    disjointFirst := p.disjoint_first
    disjointSecond := p.disjoint_second
    occupied := fun _ => m.holderLabel a
    occupied_mem := fun _ => Finset.mem_univ _
    cutoff := fun _ => s.rank (m.holderLabel a) a
    cutoff_ok := fun _ => le_min (m.released a) le_rfl
    physicalGain := gain
    observed := fun j => (s.frozen_gain h i a j m.holderLabel
      ((m.released i).trans (m.depth_bound _))).ge
    current_holder := fun he _ => m.chosenHolder a he
    observerFirst := pick₁
    first_subset := ?_
    first_quota := ?_
    first_highest := ?_
    observerSecond := pick₂
    second_subset := ?_
    second_quota := ?_
    second_highest := ?_
    shares := paidValue (μ i) m.share
    share_nonneg := paidValue_nonneg (μ i) m.share
    division := ?_
    fair := ?_
    settlement := ?_ }
  · by_cases hi : g < rank i
    · simpa [pick₁, hi] using (p.phaseOne_witness (m.firstTurn i hi)).1
    · simp [pick₁,hi]
  · intro hi
    change g < rank i at hi
    simpa [pick₁,hi] using (p.phaseOne_witness (m.firstTurn i hi)).2.1.le
  · intro hi u hu t ht
    change g < rank i at hi
    exact (p.phaseOne_witness (m.firstTurn i hi)).2.2 u hu t (by simpa [pick₁,hi] using ht)
  · by_cases hi : rank i ≤ g
    · simpa [pick₂,hi] using (p.phaseTwo_witness (m.secondTurn i hi)).1
    · simp [pick₂,hi]
  · intro hi
    change rank i ≤ g at hi
    simpa [pick₂,hi] using secondQuota hi
  · intro hi u hu t ht
    change rank i ≤ g at hi
    change _ - _ ≤ _ - _
    have hh := (p.phaseTwo_witness (m.secondTurn i hi)).2.2 u hu t (by simpa [pick₂,hi] using ht)
    exact (m.strip_delta i u).le.trans (hh.trans (m.strip_delta i t).symm.le)
  · let old := fun j => stripPrefix (s.strip j m.k) g
    let newp := fun j => stripPrefix (s.strip j m.k) (g+1)
    have ce (j : J) : newp j \ old j = s.strip j m.k g := (next_eq_difference (s.strips_disjoint j m.k) g).symm
    have eqfun : (fun j => newp j \ old j) = (fun j => s.strip j m.k g) := funext ce
    apply division_sum (μ i) p.secondSet old newp (fun j _ => prefix_mono _ (Nat.le_succ _))
        (fun j _ => prefix_measurable (s.strip_meas j m.k) g)
        (fun j _ => prefix_measurable (s.strip_meas j m.k) (g+1))
    · rw [eqfun]; exact m.pool_separate
    · rw [eqfun]; exact m.division
  · intro hi z hz
    have hri : rank i < g+1 := Nat.lt_succ_of_le hi
    let idx : Fin (g+1) := ⟨rank i,hri⟩
    have he : m.member idx = i := m.member_rank i hri
    apply paidValue_fair (μ i) m.share idx _ z (Nat.lt_succ_of_le hz)
    intro b
    have hh := m.envy idx b
    change (μ (m.member idx)).real (m.share b) ≤ (μ (m.member idx)).real (m.share idx) at hh
    rw [he] at hh
    exact hh
  · have ds : Disjoint p.firstSet p.secondSet :=
      p.disjoint_first.mono_right Finset.subset_union_left
    simpa only [Nat.lt_succ_iff] using
      settlement (μ i) p.firstSet p.secondSet ds (x.bank i) (x.bank a)
        (award s m.holderLabel i) (award s m.holderLabel a)
        m.share (rank i) (rank a) (m.deposits i) (m.deposits a)

/-- A run using actual physical deposits preserves the pairwise reserve
with the very same ranked selections for every observer. -/
theorem preserves_account (h : s.Measured μ) (i a : A) :
    ((s.table h i a).account (x.account (μ i) i a)).reserve ≤ (x.account (μ i) i a).frozenGap →
    ((s.table h i a).account (m.finish.account (μ i) i a)).reserve ≤
      (m.finish.account (μ i) i a).frozenGap :=
  (m.toTableMove h i a).preserves

end PhysicalMove
end AzizMackenzie.GoLeftPhysical

