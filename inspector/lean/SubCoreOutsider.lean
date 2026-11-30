import SubCoreGuard

namespace AzizMackenzie.SubCoreMachine
open Records Records.ContestBatch Target
variable {n : ℕ}

theorem stageTarget_ge (w : World n) (f : Call n) (free : List (Id n)) (i : Id n) :
    (f.benchmark i).read w.d ≤ stageTarget w f free i := by
  unfold stageTarget
  split
  · exact le_rfl
  · exact le_max_left _ _

/-- A contestant who does not win an initial mark can afford the best
uncontested whole piece. The proof uses the same marks actually returned
by the pass. No auxiliary choice of a tie-breaking profile is required. -/
theorem initial_outsider_affords (v : Profile n) (tables : Id n → SuffixCut.Table n)
    (w : World n) (f : Call n) (valid : Configuration v tables w f) (feas : Feasible w f)
    (players labels free : List (Id n)) (subset : ∀ a ∈ players, a ∈ f.agents)
    (partition : ∀ k ∈ f.labels, k ∈ labels ∨ k ∈ free)
    {z : Book n} (b : Book n) (start : bookWorld b = w)
    (bench : ∀ i, b.target i = stageTarget (bookWorld b) f free i)
    (hist : ContestQuery.Pass (RecordQuery.physical v tables) f.margin (players.product labels) b z)
    (sound : Sound z f.margin (fun k => 2*k.val+1) (RecordQuery.physical v tables))
    (all : z.log.map Entry.pair = (players.product labels).reverse)
    (i k : Id n) (participant : i ∈ players) (favoriteAt : favorite w i f.margin free = some k)
    (freeLabel : ∀ k ∈ free, k ∈ f.labels)
    (lost : hasAgent (initialWinners (bookWorld z) z.log players labels) i = false) :
    (f.benchmark i).read w.d ≤ w.records.score i (f.margin k) := by
  subst w
  by_contra! tooHigh
  obtain ⟨allow,fav⟩ := favorite_spec _ _ _ _ favoriteAt
  rcases feas i (subset i participant) with zero | hasAnchor
  · rw [zero] at tooHigh
    exact (not_lt_of_ge (valid.positive k (freeLabel k allow) i).le) tooHigh
  let anchor := Classical.choice hasAnchor
  have contested : anchor.label ∈ labels := by
    rcases partition _ anchor.allowed with asked | outside
    · exact asked
    · have cap := (anchor.inside i).trans (fav _ outside)
      exact (lt_irrefl _ (anchor.owner.trans_le cap |>.trans tooHigh)).elim
  have g := pass_changes hist valid.valid valid.separate
  let cash := fun a => (⟨b.d,b.target a⟩ : Scalar)
  have ret := pass_targets hist cash (fun _ => le_rfl) (fun a => Scalar.read_birth (cash a))
  have own : b.target i = (f.benchmark i).read b.d := by
    rw [bench,stageTarget,favoriteAt]
    exact max_eq_left tooHigh.le
  have owner : z.target i < z.state.score i anchor.rid := by
    have lt : (Quantity.scalar (cash i)).read (bookWorld b) <
        (Quantity.entry i anchor.label anchor.rid).read (bookWorld b) :=
      (Scalar.read_birth (cash i)).trans_lt (own.trans_lt anchor.owner)
    exact (ret i) ▸ g.strict (.scalar (cash i)) (.entry i anchor.label anchor.rid)
      (le_refl _) anchor.named lt
  have rivals (j) (hj : j ∈ players) (ne : j ≠ i) :
      z.state.score j anchor.rid < z.target j := by
    have lb := (stageTarget_ge (bookWorld b) f free j).trans_eq (bench j).symm
    have lt : (Quantity.entry j anchor.label anchor.rid).read (bookWorld b) <
        (Quantity.scalar (cash j)).read (bookWorld b) :=
      ((anchor.rival j (subset j hj) ne).trans_le lb).trans_eq (Scalar.read_birth (cash j)).symm
    exact (ret j) ▸ g.strict (.entry j anchor.label anchor.rid) (.scalar (cash j))
      anchor.named (le_refl _) lt
  have yes := binding_wins sound players labels all i _ _ participant contested
    (g.names _ _ anchor.named) (g.same_label_le valid.valid anchor.named
      (valid.marginNames _) _ (anchor.inside i)) owner rivals
  simp [lost] at yes

end AzizMackenzie.SubCoreMachine
