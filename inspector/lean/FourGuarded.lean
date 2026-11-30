import FourCompactPhases

/-! Algorithm 5 starts a new cutter only while that cutter has fewer
than two dominations. The finite test uses the recorded physical values. -/
namespace AzizMackenzie.FourGuarded
open Target FourPhase FourPhases FourCompactPhases FourStage
abbrev A := Fin 4
abbrev Table := FourMarks.Table

private def reserve {k} (n : ℕ) (t : Program 4 k) : Program 4 (k+n) :=
  cast (congrArg (Program 4) (Nat.add_comm n k)) (CompileTrim.liftBy n t)
private theorem reserve_ok {k} (P : Profile 4) (n : ℕ) (t : Program 4 k) (h : Verified P t) :
    Verified P (reserve n t) := by
  have changeBudget {a b : ℕ} (e : a=b) (p : Program 4 a) (ok : Verified P p) :
      Verified P (cast (congrArg (Program 4) e) p) := by cases e; exact ok
  exact changeBudget (Nat.add_comm n k) _ (CompileTrim.liftBy_ok P n t h)

noncomputable def run {k} (opt : Options) :
    (cs : List A) → (A → Table) → Table → ((A → Table) → Table → Program 4 k) →
      Program 4 (FourCompactPhases.depth k cs.length)
  | [], old, left, next => next old left
  | c::cs, old, left, next => by
    classical
    exact if Two old left c then reserve 120 (run opt cs old left next) else
      five (orderCutter c) (opt.tie c) (opt.markOrder c) (opt.proposed c)
        left (fun a r => run opt cs (append old a) r next)

theorem run_ok {k} (P : Profile 4) (opt : Options) (cs : List A)
    (src : Table) (old : A → Table) (left : Table) (done : Finset A)
    (s : State P src old left done) (next : (A → Table) → Table → Program 4 k)
    (post : ∀ a r, State P src a r (cs.toFinset ∪ done) → Verified P (next a r)) :
    Verified P (run opt cs old left next) := by
  classical
  induction cs generalizing old left done with
  | nil => exact post _ _ (by simpa using s)
  | cons c cs ih =>
    have finish (a : A → Table) (r : Table)
        (t : State P src a r (cs.toFinset ∪ insert c done)) := post a r (by simpa [Finset.union_insert] using t)
    by_cases already : Two old left c
    · simp only [run,if_pos already]
      have enlarged : State P src old left (insert c done) := by
        refine ⟨s.stage,s.fair,?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact already
        · exact s.doneAt i hi
      apply reserve_ok P 120
      exact ih old left (insert c done) enlarged finish
    · simp only [run,if_neg already]
      apply five_ok P _ _ _ _ _ _ s.stage.validLeft s.stage.ordered
      intro a r h
      have e : orderCutter c 3 = c := Equiv.swap_apply_left ..
      rw [e] at h
      exact ih _ _ _ (advance s h) finish

end AzizMackenzie.FourGuarded



