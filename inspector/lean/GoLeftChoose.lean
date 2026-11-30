import GoLeft
import GoLeftSums

/-! Construct both sets of discards and identify every participating selector's
own choices. Work from the measured weights on one isomorphic family. Equal
weights may be resolved in any fixed way. -/

noncomputable section
namespace AzizMackenzie.GoLeftPhysical

variable {J A : Type*} [DecidableEq J] [DecidableEq A]

structure Phase (pool : Finset J) (agents : List A) (w : A → J → ℝ) (q : ℕ) where
  keep : Finset J
  picks : A → Finset J
  retained : keep ⊆ pool
  count : keep.card + agents.length * q = pool.card
  size : ∀ i ∈ agents, (picks i).card = q
  discarded : ∀ i ∈ agents, picks i ⊆ pool \ keep
  separate : ∀ i ∈ agents, ∀ h ∈ agents, i ≠ h → Disjoint (picks i) (picks h)
  best : ∀ i ∈ agents, ∀ u ∈ keep, ∀ t ∈ picks i, w i u ≤ w i t
  covered : ∀ x ∈ pool \ keep, ∃ i ∈ agents, x ∈ picks i

/-- Realize the listed turns from left to right. At each turn the full quota
is taken from the current pool. Every final survivor was available then. -/
def choosePhase (pool : Finset J) (agents : List A) (w : A → J → ℝ) (q : ℕ)
    (unique : agents.Nodup) (fits : agents.length * q ≤ pool.card) :
    Phase pool agents w q := by
  classical
  induction agents generalizing pool with
  | nil =>
    exact ⟨pool, fun _ => ∅, Finset.Subset.refl _, by simp, by simp, by simp,
      by simp, by simp, by simp⟩
  | cons i rest ih =>
    have hfit : rest.length * q + q ≤ pool.card := by
      simpa [Nat.succ_mul] using fits
    have existsChosen := GoLeftSums.exists_top (w i) pool q (by omega)
    let chosen := Classical.choose existsChosen
    obtain ⟨subset, card, top⟩ := Classical.choose_spec existsChosen
    have hcard : (pool \ chosen).card = pool.card - q := by
      rw [Finset.card_sdiff_of_subset subset, card]
    let tail := ih (pool \ chosen) (List.nodup_cons.mp unique).2 (by rw [hcard]; omega)
    have old {j : A} (hj : j ∈ rest) : j ≠ i := by
      intro eq
      exact (List.nodup_cons.mp unique).1 (eq ▸ hj)
    let picks := fun h : A => if h = i then chosen else tail.picks h
    have tailWithin {h : A} (hh : h ∈ rest) {x : J} (hx : x ∈ tail.picks h) :
        x ∈ pool \ chosen := (Finset.mem_sdiff.mp (tail.discarded h hh hx)).1
    have free : ∀ x ∈ tail.keep, x ∉ chosen := fun x hx =>
      (Finset.mem_sdiff.mp (tail.retained hx)).2
    refine ⟨tail.keep, picks, fun _ hx => (Finset.mem_sdiff.mp (tail.retained hx)).1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hc := tail.count
      rw [hcard] at hc
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hh
      · simpa [picks] using card
      · simpa [picks, old hh] using tail.size h hh
    · intro h hh x hx
      rcases List.mem_cons.mp hh with rfl | hh
      · have hx' : x ∈ chosen := by simpa [picks] using hx
        exact Finset.mem_sdiff.mpr ⟨subset hx', fun hmem => free x hmem hx'⟩
      · have hx' : x ∈ tail.picks h := by simpa [picks, old hh] using hx
        have e := Finset.mem_sdiff.mp (tail.discarded h hh hx')
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp e.1).1, e.2⟩
    · intro h hh l hl ne
      by_cases same : h = i
      · subst h
        have hl' : l ∈ rest := (List.mem_cons.mp hl).resolve_left (Ne.symm ne)
        simp only [picks, if_pos rfl, if_neg (old hl')]
        exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (tailWithin hl' hy)).2 hx
      · have hh' : h ∈ rest := (List.mem_cons.mp hh).resolve_left same
        by_cases sameL : l = i
        · subst l
          simp only [picks, if_neg same, if_pos rfl]
          exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (tailWithin hh' hx)).2 hy
        · have hl' : l ∈ rest := (List.mem_cons.mp hl).resolve_left sameL
          simpa [picks,same,sameL] using tail.separate h hh' l hl' ne
    · intro h hh u hu t ht
      rcases List.mem_cons.mp hh with rfl | hh
      · exact top u (Finset.mem_sdiff.mp (tail.retained hu)).1 (free u hu) t
          (by simpa [picks] using ht)
      · exact tail.best h hh u hu t (by simpa [picks, old hh] using ht)
    · intro x hx
      by_cases inChosen : x ∈ chosen
      · exact ⟨i, by simp, by simpa [picks] using inChosen⟩
      · obtain ⟨inPool, notKept⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨h, hh, picked⟩ := tail.covered x
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inPool, inChosen⟩, notKept⟩)
        exact ⟨h, List.mem_cons_of_mem _ hh, by simpa [picks, old hh] using picked⟩

structure RoundPlan (pool : Finset J) (first second : List A) (v w : A → J → ℝ)
    (n l : ℕ) where
  firstQuota : ℕ
  nextSize : ℕ
  stageOne : Phase pool first v firstQuota
  stageTwo : Phase stageOne.keep second w (n * nextSize)
  middleSize : stageOne.keep.card = firstQuota
  finalSize : stageTwo.keep.card = nextSize
  firstEq : firstQuota = pool.card / (n - l + 1)
  secondEq : n * nextSize = stageOne.keep.card * n / (l * n + 1)
  nonempty : 0 < nextSize

/-- Realize the written discard instructions for a fresh family/rank pair
and the manuscript's divisible initial stock. -/
def planQuotas {n : ℕ} {free : Finset (GoLeft.Attachment n)} {a : GoLeft.Attachment n}
    (fresh : a ∈ free) (pool : Finset J) (size : pool.card = GoLeft.stock free)
    (first second : List A) (v w : A → J → ℝ) (distinct₁ : first.Nodup)
    (distinct₂ : second.Nodup) (len₁ : first.length = n-GoLeft.rank a)
    (len₂ : second.length = GoLeft.rank a) :
    RoundPlan pool first second v w n (GoLeft.rank a) := by
  classical
  let q := Classical.choose (GoLeft.exact_quotas fresh)
  let t := Classical.choose (Classical.choose_spec (GoLeft.exact_quotas fresh))
  obtain ⟨_, ht, preCount, middleCount, qeq, teq, _⟩ := Classical.choose_spec
    (Classical.choose_spec (GoLeft.exact_quotas fresh))
  change GoLeft.stock free = (n-GoLeft.rank a)*q + q at preCount
  change q = GoLeft.rank a*(n*t) + t at middleCount
  let stageOne := choosePhase pool first v q distinct₁ (by rw [len₁, size, preCount]; omega)
  have mid : stageOne.keep.card = q := by
    have h := stageOne.count
    rw [len₁, size, preCount] at h
    omega
  let stageTwo := choosePhase stageOne.keep second w (n*t) distinct₂ (by
    rw [len₂, mid]; omega)
  have endSize : stageTwo.keep.card = t := by
    have h := stageTwo.count
    rw [len₂, mid] at h
    omega
  exact ⟨q,t,stageOne,stageTwo,mid,endSize, by rw [size]; exact qeq.symm,
    by rw [mid]; exact teq.symm, ht⟩

/-- In the paper's indexing scheme the agent order begins with the original
owner, then the ordered extractors, then all remaining agents. The first
discard phase is its suffix and the second is its prefix. -/
def planForOrder {n : ℕ} {free : Finset (GoLeft.Attachment n)} {a : GoLeft.Attachment n}
    (fresh : a ∈ free) (pool : Finset J) (size : pool.card = GoLeft.stock free)
    (agents : List A) (unique : agents.Nodup) (count : agents.length = n)
    (v w : A → J → ℝ) :
    RoundPlan pool (agents.drop (GoLeft.rank a)) (agents.take (GoLeft.rank a))
      v w n (GoLeft.rank a) :=
  planQuotas fresh pool size _ _ v w
    (List.Nodup.sublist (List.drop_sublist _ _) unique)
    (List.Nodup.sublist (List.take_sublist _ _) unique)
    (by simp [count]) (List.length_take_of_le (by rw [count]; exact (GoLeft.rank_bounds a).2.le))

namespace RoundPlan
variable {pool : Finset J} {first second : List A} {v w : A → J → ℝ} {n l : ℕ}
variable (p : RoundPlan pool first second v w n l)

def firstSet := pool \ p.stageOne.keep
def secondSet := p.stageOne.keep \ p.stageTwo.keep

theorem second_partition : p.secondSet ∪ p.stageTwo.keep = p.stageOne.keep := by
  exact Finset.sdiff_union_of_subset p.stageTwo.retained

theorem partition : pool = p.firstSet ∪ (p.secondSet ∪ p.stageTwo.keep) := by
  rw [p.second_partition]
  exact (Finset.sdiff_union_of_subset p.stageOne.retained).symm

theorem disjoint_first : Disjoint p.firstSet (p.secondSet ∪ p.stageTwo.keep) := by
  rw [p.second_partition]
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy

theorem disjoint_second : Disjoint p.secondSet p.stageTwo.keep :=
  Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy

theorem phaseOne_witness {i : A} (hi : i ∈ first) :
    p.stageOne.picks i ⊆ p.firstSet ∧
    (p.secondSet ∪ p.stageTwo.keep).card = (p.stageOne.picks i).card ∧
    ∀ u ∈ p.secondSet ∪ p.stageTwo.keep, ∀ t ∈ p.stageOne.picks i, v i u ≤ v i t := by
  rw [p.second_partition]
  exact ⟨p.stageOne.discarded i hi, p.middleSize.trans (p.stageOne.size i hi).symm,
    p.stageOne.best i hi⟩

theorem phaseTwo_witness {i : A} (hi : i ∈ second) :
    p.stageTwo.picks i ⊆ p.secondSet ∧
    n*p.stageTwo.keep.card = (p.stageTwo.picks i).card ∧
    ∀ u ∈ p.stageTwo.keep, ∀ t ∈ p.stageTwo.picks i, w i u ≤ w i t := by
  exact ⟨p.stageTwo.discarded i hi, by rw [p.finalSize, p.stageTwo.size i hi],
    p.stageTwo.best i hi⟩

end RoundPlan

/-- The actual final survivor set matches the unused factors, so it can be
fed back into the same construction at the next attachment. -/
theorem survivor_stock {n : ℕ} {free : Finset (GoLeft.Attachment n)} {a : GoLeft.Attachment n}
    (fresh : a ∈ free) {pool : Finset J} (size : pool.card = GoLeft.stock free)
    {first second : List A} {v w : A → J → ℝ}
    (p : RoundPlan pool first second v w n (GoLeft.rank a)) :
    p.stageTwo.keep.card = GoLeft.stock (free.erase a) := by
  obtain ⟨q,t,_,_,_,_,qeq,teq,stock⟩ := GoLeft.exact_quotas fresh
  have mid : p.stageOne.keep.card = q := by rw [p.middleSize, p.firstEq, size, qeq]
  have prod := p.secondEq
  rw [mid, teq] at prod
  have hn : 0 < n := Nat.zero_lt_of_lt (GoLeft.rank_bounds a).2
  exact p.finalSize.trans ((Nat.eq_of_mul_eq_mul_left hn prod).trans stock)

end AzizMackenzie.GoLeftPhysical

