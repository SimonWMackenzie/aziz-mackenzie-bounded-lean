import RelativeCosts

/-! Compare a stopped computation with the same computation followed
by more questions. Every additional question is charged to the single
continuation which executes, independently of either tree's padding. -/
namespace AzizMackenzie.QueryContinuation
open Target RelativeCosts
variable {n k l : ℕ} (v : Profile n) (B : ℕ)

def Extends (p : Program n k) (q : Program n l) : Prop :=
  ∀ u a, Runs v q u a → ∃ s t, Runs v p s t ∧ u≤s+B

theorem finish (a : Allocation n) (q : Program n B) : Extends v B (.done (k:=k) a) q :=
  fun u out r => ⟨0,a,.done _,by simpa using height_of_run r⟩

theorem both_done (a d : Allocation n) : Extends v B (.done (k:=k) a) (.done (k:=l) d) := by
  intro u out r
  cases r
  exact ⟨0,a,.done _,by omega⟩

theorem eval_same (i : Fin n) (a e : Point) {f : ℝ → Program n k} {g : ℝ → Program n l}
    (h : ∀ x, Extends v B (f x) (g x)) : Extends v B (.eval i a e f) (.eval i a e g) := by
  intro u out r
  cases r with | eval le tail =>
    obtain ⟨s,t,small,paid⟩ := h _ _ _ tail
    exact ⟨s+1,t,.eval le small,by omega⟩

theorem cut_same (i : Fin n) (a : Point) (t : ℝ) {f : Point → Program n k} {g : Point → Program n l}
    (h : ∀ x, Extends v B (f x) (g x)) : Extends v B (.cut i a t f) (.cut i a t g) := by
  intro u out r
  cases r with | cut legal tail =>
    obtain ⟨s,a,small,paid⟩ := h _ _ _ tail
    exact ⟨s+1,a,.cut legal small,by omega⟩

theorem pad_spare {k' l'} {p : Program n k} {q : Program n l} (h : Extends v B p q)
    (a : k≤k') (b : l≤l') :
    Extends v B (SubCoreMachine.spare a p) (SubCoreMachine.spare b q) := by
  intro u out r
  obtain ⟨s,t,small,pay⟩ := h _ _ ((runs_spare v b _ _ _).mp r)
  exact ⟨s,t,(runs_spare v a _ _ _).mpr small,pay⟩

private def padding (m : ℕ) (p : Program n k) : Program n (k+m) :=
  cast (congrArg (Program n) (Nat.add_comm m k)) (CompileTrim.liftBy m p)

private theorem pad_runs (m : ℕ) (p : Program n k) (u a) : Runs v (padding m p) u a ↔ Runs v p u a := by
  have tr {j j'} (e : j=j') (p : Program n j) :
      Runs v (cast (congrArg (Program n) e) p) u a ↔ Runs v p u a := by cases e; rfl
  exact (tr (Nat.add_comm m k) _).trans (runs_lift v m p u a)

theorem pad_equal (m : ℕ) {p : Program n k} {q : Program n l} (h : Extends v B p q) :
    Extends v B (padding m p) (padding m q) := by
  intro u a r
  obtain ⟨s,t,small,pay⟩ := h _ _ ((pad_runs v m _ _ _).mp r)
  exact ⟨s,t,(pad_runs v m _ _ _).mpr small,pay⟩

theorem read_vector (a e : Point) (m : ℕ) (who : Fin m → Fin n)
    (x : (Fin m → ℝ) → Program n k) (y : (Fin m → ℝ) → Program n l)
    (h : ∀ vals, Extends v B (x vals) (y vals)) :
    Extends v B (CompileTrim.readVector a e m who x) (CompileTrim.readVector a e m who y) := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    apply eval_same
    intro z
    exact ih _ _ _ (fun rest => h _)

theorem split (i : Fin n) (xs : SuffixCut.Table n) (target : ℝ)
    (x : Physical.Result n → Program n k) (y : Physical.Result n → Program n l)
    (h : ∀ result, Extends v B (x result) (y result)) :
    Extends v B (CompileTrim.split i xs target x) (CompileTrim.split i xs target y) := by
  induction xs generalizing target x y with
  | nil => exact pad_equal v B _ (h _)
  | cons c xs ih =>
    simp only [CompileTrim.split]
    by_cases tiny : target≤0
    · simp only [if_pos tiny]
      exact pad_equal v B _ (h _)
    · simp only [if_neg tiny]
      by_cases full : c.cached i≤target
      · simp only [if_pos full]
        apply ih
        exact fun r => h _
      · simp only [if_neg full]
        apply cut_same
        intro ans
        apply read_vector
        exact fun vals => h _

theorem suffix (i : Fin n) (xs : SuffixCut.Table n) (target : ℝ)
    (x : ℝ → (Fin n → ℝ) → Program n k) (y : ℝ → (Fin n → ℝ) → Program n l)
    (h : ∀ a vals, Extends v B (x a vals) (y a vals)) :
    Extends v B (SuffixCut.run i xs target x) (SuffixCut.run i xs target y) := by
  apply split; exact fun r => h _ _

end AzizMackenzie.QueryContinuation
