import RecordQuery
import ContestBatch

/-! The contest's actual loop of symbolic trims, as one Robertson--Webb
decision tree. Affordable pairs insert a mark into the evolving record
table; other pairs log the strict inequality that led the protocol to skip
that mark. All physical answers remain local to their query continuations. -/

namespace AzizMackenzie.ContestQuery

open Target Records
open Records.ContestBatch

variable {K : Type} [DecidableEq K] {n budget : ℕ}

private def widen (m : ℕ) (s : Program n budget) : Program n (budget+m) :=
  cast (congrArg (Program n) (Nat.add_comm m budget)) (CompileTrim.liftBy m s)

private theorem transport_ok (p : Profile n) {a b : ℕ} (h : a = b) (s : Program n a) :
    Verified p s → Verified p (cast (congrArg (Program n) h) s) := by
  cases h
  exact id

private theorem widen_ok (p : Profile n) (m : ℕ) (s : Program n budget) :
    Verified p s → Verified p (widen m s) := fun h =>
  transport_ok p (Nat.add_comm m budget) _ (CompileTrim.liftBy_ok p m s h)

/-- One eligible pair, starting at its current named margin. -/
noncomputable def step (tables : K → SuffixCut.Table n) (margin : K → ℕ)
    (p : Fin n × K) (w : Book (Fin n) K) (next : Book (Fin n) K → Program n budget) :
    Program n (budget+(n+1)) :=
  if w.target p.1 ≤ w.state.score p.1 (margin p.2) then
    match seekMargin (margin p.2) (w.state.chain p.2) with
    | none => .done (fun _ => [])
    | some (hidden, tail) => RecordQuery.run w.state tables p.2 p.1 (w.target p.1)
        hidden (margin p.2) tail (fun z => next (putMark w p z))
  else widen (n+1) (next (skip w p))

/-- One actual change of the record table in the marking pass. The cut
function in the witness records only this query's answer. -/
inductive Transition (phys : K → Fin n → ℝ → ℝ) (margin : K → ℕ)
    (p : Fin n × K) (w : Book (Fin n) K) : Book (Fin n) K → Prop
  | skip (small : w.state.score p.1 (margin p.2) < w.target p.1) :
      Transition phys margin p w (Records.ContestBatch.skip w p)
  | place (cut : ℝ → ℝ → ℝ) {z : State (Fin n) K (w.d+1)}
      (made : markFrom w.state p.2 p.1 (w.target p.1) (margin p.2) cut (phys p.2) = some z)
      (can : w.target p.1 ≤ w.state.score p.1 (margin p.2)) (valid : Valid z phys) :
      Transition phys margin p w (putMark w p z)

inductive Pass (phys : K → Fin n → ℝ → ℝ) (margin : K → ℕ) :
    List (Fin n × K) → Book (Fin n) K → Book (Fin n) K → Prop
  | nil (w) : Pass phys margin [] w w
  | cons {p ps w z out} (head : Transition phys margin p w z)
      (tail : Pass phys margin ps z out) : Pass phys margin (p::ps) w out

theorem step_history (v : Profile n) (tables : K → SuffixCut.Table n) (margin last : K → ℕ)
    (p : Fin n × K) (w : Book (Fin n) K) (sound : Sound w margin last (RecordQuery.physical v tables))
    (table : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (ord : ∀ k, IntervalLists.Ordered ((tables k).map Physical.Cell.ends))
    (fresh : ∀ e ∈ w.log, e.pair ≠ p) (next : Book (Fin n) K → Program n budget)
    (post : ∀ z, Sound z margin last (RecordQuery.physical v tables) →
        z.log.map Entry.pair = p :: w.log.map Entry.pair →
        Transition (RecordQuery.physical v tables) margin p w z → Verified v (next z)) :
    Verified v (step tables margin p w next) := by
  by_cases can : w.target p.1 ≤ w.state.score p.1 (margin p.2)
  · obtain ⟨init,hc⟩ := List.getLast?_eq_some_iff.mp (sound.ends p.2)
    have ne : margin p.2 ≠ last p.2 := by
      intro h
      rw [h] at can
      exact (not_lt_of_ge can) (sound.positive _ _)
    have avail := sound.available p.2
    rw [hc] at avail
    have im : margin p.2 ∈ init := by simpa [ne] using avail
    obtain ⟨hidden,mid,found,shape⟩ := seek_before_last _ _ init im
    rw [step, if_pos can, hc, found]
    have hs : w.state.chain p.2 = hidden ++ margin p.2 :: (mid ++ [last p.2]) := by
      simp [hc, shape, List.append_assoc]
    apply RecordQuery.run_ok v w.state tables p.2 p.1 _ hidden (margin p.2) mid _ hs can
      (sound.positive _ _) sound.valid (table _) (ord _)
    intro z marked rel
    obtain ⟨cut,he⟩ := rel
    have made : markFrom w.state p.2 p.1 (w.target p.1) (margin p.2) cut
        (RecordQuery.physical v tables p.2) = some z := by
      simpa [markFrom,hc,found] using he
    apply post _ _ rfl (.place cut made can marked.1)
    exact made_sound sound fresh made marked.1
      marked.2.2.1 marked.2.2.2.1 can
  · rw [step, if_neg can]
    apply widen_ok
    apply post _ _ rfl (.skip (lt_of_not_ge can))
    exact skip_sound sound (lt_of_not_ge can)

/-- A batch pays at most n+1 additional queries per listed pair, including
the recording evaluations. A skipped or cached mark uses no new queries. -/
def height (n budget : ℕ) : List (Fin n × K) → ℕ
  | [] => budget
  | _::ps => height n budget ps + (n+1)

theorem height_eq (ps : List (Fin n × K)) : height n budget ps = budget + ps.length*(n+1) := by
  induction ps with
  | nil => simp [height]
  | cons p ps ih => simp [height, ih, Nat.add_mul, Nat.add_assoc]

noncomputable def run (tables : K → SuffixCut.Table n) (margin : K → ℕ) :
    (ps : List (Fin n × K)) → Book (Fin n) K → (Book (Fin n) K → Program n budget) →
      Program n (height n budget ps)
  | [], w, next => next w
  | p :: ps, w, next => step tables margin p w (fun z => run tables margin ps z next)

theorem run_history (v : Profile n) (tables : K → SuffixCut.Table n) (margin last : K → ℕ)
    (table : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (ord : ∀ k, IntervalLists.Ordered ((tables k).map Physical.Cell.ends))
    (ps : List (Fin n × K)) (unique : ps.Nodup) (w : Book (Fin n) K)
    (sound : Sound w margin last (RecordQuery.physical v tables))
    (fresh : ∀ p ∈ ps, p ∉ w.log.map Entry.pair) (next : Book (Fin n) K → Program n budget)
    (post : ∀ z, Sound z margin last (RecordQuery.physical v tables) →
      z.log.map Entry.pair = ps.reverse ++ w.log.map Entry.pair →
      Pass (RecordQuery.physical v tables) margin ps w z → Verified v (next z)) :
    Verified v (run tables margin ps w next) := by
  induction ps generalizing w with
  | nil => exact post w sound (by simp) (.nil w)
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.nodup_cons.mp unique
    apply step_history v tables margin last p w sound table ord
      (fun e he eq => fresh p List.mem_cons_self (eq ▸ List.mem_map_of_mem he))
    intro z good seen head
    apply ih hs z good
    · intro q hq
      rw [seen]
      intro hmem
      rcases List.mem_cons.mp hmem with eq | prev
      · exact hp (eq ▸ hq)
      · exact fresh q (List.mem_cons_of_mem _ hq) prev
    · intro out cert log tail
      exact post out cert (by simp [log,seen]) (.cons head tail)

theorem run_ok (v : Profile n) (tables : K → SuffixCut.Table n) (margin last : K → ℕ)
    (table : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (ord : ∀ k, IntervalLists.Ordered ((tables k).map Physical.Cell.ends))
    (ps : List (Fin n × K)) (unique : ps.Nodup) (w : Book (Fin n) K)
    (sound : Sound w margin last (RecordQuery.physical v tables))
    (fresh : ∀ p ∈ ps, p ∉ w.log.map Entry.pair) (next : Book (Fin n) K → Program n budget)
    (post : ∀ z, Sound z margin last (RecordQuery.physical v tables) →
      z.log.map Entry.pair = ps.reverse ++ w.log.map Entry.pair → Verified v (next z)) :
    Verified v (run tables margin ps w next) :=
  run_history v tables margin last table ord ps unique w sound fresh next
    (fun z good seen _ => post z good seen)

end AzizMackenzie.ContestQuery
