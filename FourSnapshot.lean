import FourCoordinates
import FourDecision

/-! The physical data observed in one call of the repaired historical
four-agent Core. The same observation supplies the original symbolic
rankings, retained suffix values, and the rightmost and runner-up markers. -/
namespace AzizMackenzie.FourSnapshot
open Target FourRoundQueries
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Shape := FourShape.Shape
abbrev Table := FourMarks.Table

structure Data where
  role : Equiv.Perm A
  tie : I → Equiv.Perm A
  markOrder : Fin 2 → Equiv.Perm I
  grid : List Table
  shape : Shape
  replies : List (Physical.Result 4)

namespace Data
noncomputable def ranks (x : Data) := score x.role x.tie x.grid
noncomputable def cut (x : Data) := FourCrop.crop x.grid x.shape x.ranks x.markOrder x.replies
noncomputable def v (x : Data) := FourCoordinates.valued x.role x.cut x.shape
noncomputable def t (x : Data) (i : I) := FourCoordinates.full x.role x.grid i.castSucc
  (fallback x.shape x.ranks i)
noncomputable def want (x : Data) := FourCoordinates.choice x.role x.tie x.grid x.shape
noncomputable def win (x : Data) (a : A) (j : Fin 2) :=
  FourRunner.winner (FourTrace.pool x.ranks x.shape a) (fun i => FourTrace.observed x.replies i j)
    (x.markOrder j)
noncomputable def second (x : Data) (a : A) (j : Fin 2) :=
  FourRunner.runner (FourTrace.pool x.ranks x.shape a) (fun i => FourTrace.observed x.replies i j)
    (x.markOrder j)

structure Realized (P : Profile 4) (x : Data) : Prop where
  pattern : FourShape.Valid x.ranks x.shape
  observed : List.Forall₂ (FourMarks.Answered P) (six (request x.role x.tie x.grid x.shape)) x.replies
  grid_ok : ∀ a, Physical.TableValid (PhysicalTarget.profileVal P) (block x.grid a) ∧
    IntervalLists.Ordered ((block x.grid a).map Physical.Cell.ends)
  grid_equal : ∀ a b, FourCoordinates.full x.role x.grid 3 a =
    FourCoordinates.full x.role x.grid 3 b

theorem from_grid (P : Profile 4) (x : Data) (res : Table)
    (ord : IntervalLists.Ordered (res.map Physical.Cell.ends)) (len : x.grid.length = 4)
    (chain : ResidueGrid.Chain (PhysicalTarget.profileVal P) (x.role 3)
        (Physical.amount (x.role 3) res / 4) res x.grid)
    (val : FourShape.Valid x.ranks x.shape)
    (obs : List.Forall₂ (FourMarks.Answered P) (six (request x.role x.tie x.grid x.shape)) x.replies) :
    Realized P x := by
  have existsLabel (a : A) : block x.grid a ∈ x.grid := by
    have bound : a.val < x.grid.length := by rw [len]; exact a.isLt
    simpa [block,bound] using List.getElem_mem (l := x.grid) bound
  have vo (a : A) := chain.valid_ordered ord _ (existsLabel a)
  refine ⟨val,obs,vo,?_⟩
  intro a b
  let i := x.role 3
  have masses := (chain.physical P i ord).2.2
  change Physical.amount i (block x.grid a) = Physical.amount i (block x.grid b)
  rw [PhysicalTarget.cached_union_value P i _ (vo a).1 (vo a).2,
      PhysicalTarget.cached_union_value P i _ (vo b).1 (vo b).2]
  exact (masses _ (existsLabel a)).trans (masses _ (existsLabel b)).symm

theorem contest_facts (P : Profile 4) (x : Data) (h : Realized P x) (j : Fin 2) (a k : A)
    (s : slot x.shape j = some a) (coord : FourCoordinates.labels x.shape k = a) :
    x.win a j ≠ x.second a j ∧ x.t (x.win a j) ≤ x.v (x.win a j).castSucc k ∧
      x.v (x.second a j).castSucc k = x.t (x.second a j) ∧
      ∀ i, i ≠ x.win a j → x.v i.castSucc k ≤ x.t i := by
  have data := FourTrace.award_data P x.role x.tie (x.markOrder j) x.grid x.shape j a s
    h.pattern x.replies h.observed (h.grid_ok a).1 (h.grid_ok a).2
  have eq (i : A) : x.v i k = Physical.amount (x.role i)
      (FourTrace.held x.ranks x.replies (x.markOrder j) x.shape a j).right := by
    unfold v FourCoordinates.valued cut
    rw [coord,FourCrop.slot_crop _ _ _ h.pattern _ _ _ _ s]
  simp only [eq]
  exact data

noncomputable def contest (P : Profile 4) (x : Data) (h : Realized P x) (j : Fin 2) (a k : A)
    (s : slot x.shape j = some a) (coord : FourCoordinates.labels x.shape k = a) :
    FourAward.Contest (fun i => x.v i.castSucc) x.t k where
  winner := x.win a j
  second := x.second a j
  distinct := (contest_facts P x h j a k s coord).1
  winFloor := (contest_facts P x h j a k s coord).2.1
  secondEq := (contest_facts P x h j a k s coord).2.2.1
  others := (contest_facts P x h j a k s coord).2.2.2

theorem own_whole (x : Data) (i : I) : x.v i.castSucc (x.want i) = x.t i :=
  FourCoordinates.choice_value x.role x.tie x.markOrder x.grid x.shape x.replies i

theorem best_whole (x : Data) (i : I) (j : A)
    (full : FourCoordinates.labels x.shape j ∈ wholes x.shape) :
    x.v i.castSucc j ≤ x.v i.castSucc (x.want i) :=
  FourCoordinates.greatest_whole x.role x.tie x.markOrder x.grid x.shape x.replies i j full

theorem cutter_whole (P : Profile 4) (x : Data) (h : Realized P x) (j k : A)
    (full : FourCoordinates.labels x.shape k ∈ wholes x.shape) : x.v 3 j ≤ x.v 3 k := by
  let l := FourCoordinates.labels x.shape j
  obtain ⟨i,t,c⟩ := FourCrop.physical P x.role x.tie x.markOrder x.grid x.shape
    h.pattern x.replies h.observed (fun a => (h.grid_ok a).1) l
  have nonneg (cs : Table) (ok : Physical.TableValid (PhysicalTarget.profileVal P) cs) :
      0 ≤ Physical.amount (x.role 3) cs := by
    induction cs with
    | nil => exact le_rfl
    | cons cell tail ih =>
      have cv := ok cell (by simp)
      rw [Physical.amount,cv.values]
      exact add_nonneg ((PhysicalTarget.profileVal P _).nonneg cv.left cv.right cv.order)
        (ih (fun d hd => ok d (List.mem_cons_of_mem _ hd)))
  have le : x.v 3 j ≤ FourCoordinates.full x.role x.grid 3 l := by
    change Physical.amount (x.role 3) (x.cut l).right ≤ Physical.amount (x.role 3) (block x.grid l)
    have mass := c.conserve (x.role 3)
    have pos := nonneg _ c.leftValid
    change Physical.amount (x.role 3) (x.cut l).left + Physical.amount (x.role 3) (x.cut l).right =
      Physical.amount (x.role 3) (block x.grid l) at mass
    change 0 ≤ Physical.amount (x.role 3) (x.cut l).left at pos
    linarith
  exact le.trans_eq ((h.grid_equal _ _).trans
    (FourCoordinates.whole_value x.role x.tie x.markOrder x.grid _ x.replies 3 k full).symm)

theorem rightmost_marks (x : Data) (a : A) (j : Fin 2) (T : Finset A)
    (h : FourShape.Valid x.ranks x.shape) (pick : slot x.shape j = some a)
    (all : ∀ b, b ∉ T → b ∈ wholes x.shape) :
    FourShape.Marks x.ranks T (x.win a j) a := by
  have many := FourTrace.two_markers x.ranks x.shape h j a pick
  have act := (FourRunner.select _ many (fun i => FourTrace.observed x.replies i j)
    (x.markOrder j)).1
  have high := (Finset.mem_filter.mp act).2
  let i := x.win a j
  have better : x.ranks i (fallback x.shape x.ranks i) < x.ranks i a := high
  intro b outside
  by_cases eq : b = fallback x.shape x.ranks i
  · simpa only [eq] using better
  · exact (FourShape.best_strict _ (score_injective _ _ _ i) _ _ (all _ outside) eq).trans better
end Data
end AzizMackenzie.FourSnapshot

