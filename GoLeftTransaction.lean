import GoLeftLand
import GoLeftLayout

namespace AzizMackenzie.GoLeftPhysical
open GoLeftControl Set MeasureTheory
variable {n : ℕ} {J X : Type*} [DecidableEq J] [MeasurableSpace X]

def rotationOrders (s : Snapshots J (Fin n) X) (deficient : ∃ k, (s.extractors k).length < n-1) :
    Orders n := ⟨s.extractors,s.no_owner,s.distinct,deficient⟩

structure Turn (s : Snapshots J (Fin n) X) (x : Holdings J (Fin n) X) where
  deficient : ∃ k, (s.extractors k).length < n-1
  holder : Equiv.Perm (Fin n)
  released : Released (rotationOrders s deficient) holder x.depth
  bound : ∀ k, x.depth k ≤ (s.extractors k).length
  size : x.live.card = GoLeft.stock (unused x.depth)
  round : Round (rotationOrders s deficient) holder x.depth
  label : Fin n
  eligible : round.eligible label
  pending : x.depth label < (s.extractors label).length

namespace RoundPlan
variable {Y B : Type*} [DecidableEq Y] {pool : Finset Y} {first second : List B}
variable {w v : B → Y → ℝ} {m m' l : ℕ}

def population (p : RoundPlan pool first second w v m l) (eq : m = m') :
    RoundPlan pool first second w v m' l := eq ▸ p

@[simp] theorem population_first (p : RoundPlan pool first second w v m l) (eq : m = m') :
    (p.population eq).firstSet = p.firstSet := by subst m'; rfl

@[simp] theorem population_second (p : RoundPlan pool first second w v m l) (eq : m = m') :
    (p.population eq).secondSet = p.secondSet := by subst m'; rfl

end RoundPlan

namespace Turn
variable {s : Snapshots J (Fin n) X} {x : Holdings J (Fin n) X}
variable (t : Turn s x)

abbrev o := rotationOrders s t.deficient

theorem rank_agrees (k i : Fin n) : position t.o k i = s.rank k i := position_eq t.o k i

noncomputable def plan (w v : Fin n → J → ℝ) :=
  selectRound t.o x.depth t.label t.eligible.2 (t.bound t.label) x.live t.size w v

theorem checked_size (w v : Fin n → J → ℝ) :
    (t.plan w v).stageTwo.keep.card = GoLeft.stock (unused (advance x.depth t.label)) :=
  selectRound_stock t.o _ _ _ _ _ _ _ _

noncomputable def players := previouslyHeld t.o t.label (x.depth t.label) (t.bound t.label)

theorem player_rank (i : Fin n) (h : s.rank t.label i < x.depth t.label+1) :
    t.players ⟨s.rank t.label i,h⟩ = i := by
  have hp : position t.o t.label i < x.depth t.label+1 := (t.rank_agrees t.label i).trans_lt h
  have eq : (⟨s.rank t.label i,h⟩ : Fin (x.depth t.label+1)) = ⟨position t.o t.label i,hp⟩ :=
    Fin.ext (t.rank_agrees t.label i).symm
  rw [eq]
  exact previouslyHeld_rank t.o t.label (x.depth t.label) (t.bound _) i hp

theorem after_released (i : Fin n) :
    s.rank (t.round.after.symm i) i ≤ x.depth (t.round.after.symm i) := by
  have h := t.round.released t.released t.bound (t.round.after.symm i)
  simpa only [Equiv.apply_symm_apply,t.rank_agrees] using h

variable (μ : Fin n → Measure X) [∀ i, IsFiniteMeasure (μ i)]

abbrev weights := remaining s μ x t.label
abbrev stripWeights := newStrip s μ x t.label

noncomputable def exactPlan := t.plan (t.weights μ) (t.stripWeights μ)

/-- Actual comparisons for the two discard phases may be made using the recorded
values. The physical plan is identical whenever those values are correct. -/
theorem plan_from_cache (w v : Fin n → J → ℝ)
    (left : ∀ i j, w i j = t.weights μ i j)
    (strip : ∀ i j, v i j = t.stripWeights μ i j) :
    (t.plan w v).firstSet = (t.exactPlan μ).firstSet ∧
    (t.plan w v).secondSet = (t.exactPlan μ).secondSet ∧
    (t.plan w v).stageTwo.keep = (t.exactPlan μ).stageTwo.keep := by
  rw [show w = t.weights μ from funext fun i => funext (left i),
      show v = t.stripWeights μ from funext fun i => funext (strip i)]
  exact ⟨rfl,rfl,rfl⟩

/-- Only one genuine child allocation is required here. All selector, holder,
quota, rank, and disjointness facts for the reserve step are derived. -/
noncomputable def move (separate : SeparatedRows s) (bank : BankOutside s x)
    (share : Fin (x.depth t.label + 1) → Set X)
    (div : Main.Division (pool (t.exactPlan μ).secondSet
      (fun j => s.strip j t.label (x.depth t.label))) share)
    (envy : Main.EnvyFree (fun a => μ (t.players a)) share) : PhysicalMove s μ x := by
  let p := t.exactPlan μ
  have rem : p.firstSet ∪ p.secondSet ⊆ x.live := by
    intro j hj
    rcases Finset.mem_union.mp hj with a|b
    · exact (Finset.mem_sdiff.mp a).1
    · exact p.stageOne.retained (Finset.mem_sdiff.mp b).1
  refine {
    k := t.label
    available := t.pending
    first := outsiders t.o t.label (x.depth t.label)
    second := participants t.o t.label (x.depth t.label)
    firstTurn := fun i h => (outsiders_mem t.o t.label i _ (t.bound _)).mpr ((t.rank_agrees _ i).symm ▸ h)
    secondTurn := fun i h => (participants_mem t.o t.label i _ (t.bound _)).mpr ((t.rank_agrees _ i).symm ▸ h)
    enoughAgents := by rw [Fintype.card_fin]; have := t.eligible.2; omega
    plan := p.population (Fintype.card_fin n).symm
    holderLabel := t.round.after.symm
    released := t.after_released
    depth_bound := t.bound
    chosenHolder := fun i h => t.round.holder_of_position t.label t.eligible (t.bound _) i ((t.rank_agrees _ i).trans h)
    share := share
    member := t.players
    member_rank := t.player_rank
    pool_separate := ?_
    division := ?_
    envy := envy
    deposits := ?_ }
  · simpa only [RoundPlan.population_second] using shared_separate s separate p.secondSet t.label t.pending
  · simpa only [RoundPlan.population_second] using div
  · intro i
    simpa only [RoundPlan.population_first,RoundPlan.population_second] using cash_separate s separate x bank t.label t.bound t.pending t.round.after.symm t.after_released
      _ _ rem Finset.subset_union_right share div i

end Turn
end AzizMackenzie.GoLeftPhysical

