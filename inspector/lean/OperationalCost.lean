import RelativeCore
import ConnectedProtocol

/-! The per-call allowance is quantified over actual Robertson--Webb
executions. A continuation of height b can pay for b of the questions.
The uniform bound F pays for the SubCore call in every such context. -/
namespace AzizMackenzie.OperationalCost
open Target SubCoreMachine QueryPost SuffixCut PhysicalTarget
variable {n b : ℕ}

noncomputable def raw (i : Fin n) (t : Fin n → Table n) (bad : Failure → Program n b)
    (next : SubCoreMachine.Reply n → Program n b) :=
  compile t bad next (passes n (n-1)) (run (n-1) ⟨0,RootMeasured.initial t⟩ (rootRequest i))

/-- The labels supplied by Core and ConnectedPieces are physically separated
and have one common value for their cutter. -/
structure Labels (i : Fin n) (t : Fin n → Table n) : Prop where
  separate : ∀ k l, k≠l → Disjoint (ExtractionMarks.area (t k)) (ExtractionMarks.area (t l))
  common : ∃ price : ℝ, ∀ k, Physical.amount i (t k)=price

def Actual (n F : ℕ) : Prop :=
  ∀ (p : Profile n) (i : Fin n) (t : Fin n → Table n),
    (∀ k, Physical.TableValid (profileVal p) (t k)) →
    (∀ k, IntervalLists.Ordered ((t k).map Physical.Cell.ends)) → Labels i t →
    ∀ (b : ℕ) (bad : Failure → Program n b) (next : SubCoreMachine.Reply n → Program n b)
      (q : ℕ) (a : Allocation n), Runs p (raw i t bad next) q a → q ≤ b+F

theorem allowance (n : ℕ) : Actual n (ConnectedCuts.subCost n) := by
  intro p i t v o labels b bad next q a r
  exact RelativeCosts.height_of_run r

/-- Reindex the *same* sequence of questions at a proposed lower height.
The replacement terminal at exhaustion is unreachable on each admitted
profile by the bound on all completed queries in that context. -/
def limit : (m : ℕ) → {k : ℕ} → Program n k → Program n m
  | _,_,.done a => .done a
  | 0,_,.eval _ _ _ _ | 0,_,.cut _ _ _ _ => .done (fun _ => [])
  | m+1,_,.eval i a e f => .eval i a e fun z => limit m (f z)
  | m+1,_,.cut i a t f => .cut i a t fun x => limit m (f x)

theorem limit_ok (Q : Terminal) (v : Profile n) {k} (p : Program n k) (good : Accepts Q v p) (m : ℕ)
    (cap : ∀ q a, Runs v p q a → q ≤ m) : Accepts Q v (limit m p) := by
  induction p generalizing m with
  | done a => cases m <;> exact good
  | eval i a e f ih =>
    have fit : ∀ q r, Runs v (f (value (v.μ i) a e)) q r → q+1 ≤ m := fun q r t => cap _ r (.eval good.1 t)
    cases m with
    | zero =>
      obtain ⟨q,r,z⟩ := QueryPost.exists_run good.2
      exact False.elim (by have := fit q r z; omega)
    | succ m => exact ⟨good.1,ih _ good.2 m (fun q r h => Nat.le_of_succ_le_succ (fit q r h))⟩
  | cut i a t f ih =>
    have fit : ∀ x, Answers (v.μ i) a t x → ∀ q r, Runs v (f x) q r → q+1 ≤ m :=
      fun x hx q r h => cap _ r (.cut hx h)
    cases m with
    | zero =>
      obtain ⟨x,hx⟩ := good.1
      obtain ⟨q,r,z⟩ := QueryPost.exists_run (good.2 x hx)
      exact False.elim (by have := fit x hx q r z; omega)
    | succ m => exact ⟨good.1,fun x hx => ih x (good.2 x hx) m (fun q r h => Nat.le_of_succ_le_succ (fit x hx q r h))⟩

theorem raw_ok (Q : Terminal) (p : Profile n) (two : 2≤n) (i : Fin n) (t : Fin n → Table n)
    (valid : ∀ k, Physical.TableValid (profileVal p) (t k))
    (ord : ∀ k, IntervalLists.Ordered ((t k).map Physical.Cell.ends))
    (bad : Failure → Program n b) (next : SubCoreMachine.Reply n → Program n b)
    (post : ∀ r, Progress p t ⟨0,RootMeasured.initial t⟩ (rootRequest i) (rootRequest i).agents r → Accepts Q p (next r)) :
    Accepts Q p (raw i t bad next) := by
  let f := rootRequest i
  have ncrew : f.agents.length < (List.finRange n).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨i,by simp,by simp⟩
  have fit : f.agents.length<n := by simpa using ncrew
  have labs : f.labels.length=n := by simp [f,rootRequest]
  have depth : n-2+1=n-1 := by omega
  let w : World n := ⟨0,RootMeasured.initial t⟩
  have runOK := tight_depth p t (n-2) w f (by omega) (by omega) ((List.nodup_finRange n).filter _)
    (List.nodup_finRange n) (initial_configuration p i t valid ord) (root_feasible w i)
  rw [depth] at runOK
  exact Rules.AzizMackenzie.SubCoreMachine.compile_ok Q p t valid ord bad next post
    (run_bounded _ _ _ (root_small i)) runOK

noncomputable def fitted (F : ℕ) (i : Fin n) (t : Fin n → Table n) (bad : Failure → Program n b)
    (next : SubCoreMachine.Reply n → Program n b) : Program n (b+F) :=
  limit (b+F) (raw i t bad next)

theorem fitted_ok (Q : Terminal) (p : Profile n) (two : 2≤n) {F} (bound : Actual n F)
    (i : Fin n) (t : Fin n → Table n) (valid : ∀ k, Physical.TableValid (profileVal p) (t k))
    (ord : ∀ k, IntervalLists.Ordered ((t k).map Physical.Cell.ends)) (labels : Labels i t)
    (bad : Failure → Program n b) (next : SubCoreMachine.Reply n → Program n b)
    (post : ∀ r, Progress p t ⟨0,RootMeasured.initial t⟩ (rootRequest i) (rootRequest i).agents r → Accepts Q p (next r)) :
    Accepts Q p (fitted F i t bad next) :=
  limit_ok Q p _ (raw_ok Q p two i t valid ord bad next post) _ (bound p i t valid ord labels b bad next)

end AzizMackenzie.OperationalCost

