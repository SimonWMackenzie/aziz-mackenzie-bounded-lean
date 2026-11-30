import SubCoreProgram

/-! A uniform height bound for the concrete recursive decision tree.
It applies to all supplied answers, before fixing valuations. -/
namespace AzizMackenzie.SubCoreMachine

variable {n : ℕ} {R S : Type}

inductive Bounded : ℕ → Script n R → Prop
  | ok (k) (x) : Bounded k (.ok x)
  | fail (k) (e) : Bounded k (.fail e)
  | mark {k m a l w f} (fit : a.length*l.length ≤ n*n)
      (later : ∀ x, Bounded k (f x)) : Bounded (k+1) (.mark m a l w f)

theorem Bounded.step {k} {x : Script n R} (h : Bounded k x) : Bounded (k+1) x := by
  induction h with
  | ok => exact .ok _ _
  | fail => exact .fail _ _
  | mark fit later ih => exact .mark fit ih

theorem Bounded.mono {k b} {x : Script n R} (h : Bounded k x) (hw : k ≤ b) : Bounded b x := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hw
  clear hw
  induction c with
  | zero => exact h
  | succ c ih => exact ih.step

theorem Bounded.bind {a b} {x : Script n R} {f : R → Script n S}
    (h : Bounded a x) (hf : ∀ v, Bounded b (f v)) : Bounded (b+a) (x.bind f) := by
  induction h with
  | ok => exact (hf _).mono (Nat.le_add_right _ _)
  | fail => exact .fail _ _
  | mark fit later ih => exact .mark fit ih

def Small (f : Call n) : Prop := f.agents.length ≤ n ∧ f.labels.length ≤ n

theorem returns_bounded (child : Run n) (q) (hc : ∀ w f, Small f → Bounded q (child w f))
    (f : Call n) (players labels free : List (Id n)) (log : Log n)
    (hp : players.length ≤ n) (hl : labels.length ≤ n) (fuel w win) :
    Bounded (fuel*q) (returns child f players labels free log fuel w win) := by
  induction fuel generalizing w win with
  | zero => exact .fail _ _
  | succ d ih =>
    rw [returns, Nat.succ_mul]
    apply Bounded.bind
    · exact hc _ _ ⟨(List.length_filter_le _ _).trans hp,hl⟩
    · intro y
      split
      · split
        · exact .fail _ _
        · split
          · exact .fail _ _
          · exact .ok _ _
      · split
        · exact .fail _ _
        · split
          · exact .fail _ _
          · exact ih _ _

theorem stage_bounded (child : Run n) (q) (hc : ∀ w f, Small f → Bounded q (child w f))
    (launch : World n) (f : Call n) (hf : Small f) (w hands i) :
    Bounded (1+(n+1)*q) (stage child launch f w hands i) := by
  unfold stage
  split
  · exact .fail _ _
  · split
    · exact .ok _ _
    · rw [Nat.add_comm]
      apply Bounded.mark
      · exact Nat.mul_le_mul ((List.length_filter_le _ _).trans hf.1)
          ((List.length_filter_le _ _).trans hf.2)
      · intro z
        apply Bounded.mono (returns_bounded _ _ hc _ _ _ _ _
          ((List.length_filter_le _ _).trans hf.1) ((List.length_filter_le _ _).trans hf.2) _ _ _)
        exact Nat.mul_le_mul_right _ (Nat.succ_le_succ ((List.length_filter_le _ _).trans hf.2))

theorem stages_bounded (child : Run n) (q) (hc : ∀ w f, Small f → Bounded q (child w f))
    (launch : World n) (f : Call n) (hf : Small f) (players y) :
    Bounded (players.length*(1+(n+1)*q)) (stages child launch f players y) := by
  induction players generalizing y with
  | nil => exact .ok _ _
  | cons a rest ih =>
    rw [stages, List.length_cons, Nat.succ_mul]
    exact Bounded.bind (stage_bounded child q hc _ _ hf _ _ _) ih

theorem run_bounded (depth : ℕ) (w : World n) (f : Call n) (h : Small f) :
    Bounded (passes n depth) (run depth w f) := by
  induction depth generalizing w f with
  | zero => exact .fail _ _
  | succ d ih =>
    apply (stages_bounded _ _ ih w f h f.agents _).mono
    exact Nat.mul_le_mul_right _ h.1

theorem root_small (cutter : Id n) : Small (rootRequest cutter) := by
  constructor
  · exact (List.length_filter_le _ _).trans (by simp)
  · simp [rootRequest]

end AzizMackenzie.SubCoreMachine
