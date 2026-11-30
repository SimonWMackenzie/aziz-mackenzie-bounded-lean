import MarkWindow
import Mathlib.Data.List.Nodup

/-! A complete initial marking pass over a contest. Each eligible
agent--label pair marks once. Both the retained equalities and the
strict inequalities that justified skipping a mark hold in the final
symbolic valuation. The initial list of pairs specifies the order of
the nested loops and may contain any finite collection without repeats. -/
namespace AzizMackenzie.Records.ContestBatch

variable {A K : Type} [DecidableEq A] [DecidableEq K]

structure Entry (A K : Type) where
  pair : A × K
  record : Option ℕ

structure Book (A K : Type) where
  d : ℕ
  state : State A K d
  target : A → Value d
  log : List (Entry A K)

def skip (w : Book A K) (p : A × K) : Book A K :=
  { w with log := ⟨p,none⟩ :: w.log }

def putMark (w : Book A K) (p : A × K) (s : State A K (w.d + 1)) : Book A K :=
  ⟨w.d + 1,s,fun a => liftValue (w.target a) 0,⟨p,some w.state.next⟩ :: w.log⟩

noncomputable def step (p : A × K) (margin : K → ℕ)
    (cut : K → A → ℝ → ℝ → ℝ) (readSuffix : K → A → ℝ → ℝ)
    (w : Book A K) : Option (Book A K) :=
  if w.target p.1 ≤ w.state.score p.1 (margin p.2) then
    (markFrom w.state p.2 p.1 (w.target p.1) (margin p.2) (cut p.2 p.1) (readSuffix p.2)).map
      (putMark w p)
  else some (skip w p)

noncomputable def run (margin : K → ℕ) (cut : K → A → ℝ → ℝ → ℝ)
    (readSuffix : K → A → ℝ → ℝ) : List (A × K) → Book A K → Option (Book A K)
  | [], w => some w
  | p :: ps, w => (step p margin cut readSuffix w).bind (run margin cut readSuffix ps)

def Satisfied (w : Book A K) (margin : K → ℕ) (e : Entry A K) : Prop :=
  match e.record with
  | none => w.state.score e.pair.1 (margin e.pair.2) < w.target e.pair.1
  | some r => r ∈ w.state.chain e.pair.2 ∧ w.state.score e.pair.1 r = w.target e.pair.1

structure Sound (w : Book A K) (margin last : K → ℕ) (phys : K → A → ℝ → ℝ) : Prop where
  valid : Valid w.state phys
  separate : Separate w.state
  available : ∀ k, margin k ∈ w.state.chain k
  ends : ∀ k, (w.state.chain k).getLast? = some (last k)
  positive : ∀ k i, w.state.score i (last k) < w.target i
  live : ∀ e ∈ w.log, Satisfied w margin e
  inside : ∀ e ∈ w.log, e.record.isSome = true →
    w.target e.pair.1 < w.state.score e.pair.1 (margin e.pair.2)
  distinct : w.log.Pairwise (fun e f => ∀ r, e.record = some r → f.record ≠ some r)

def Legal (cut : K → A → ℝ → ℝ → ℝ) (phys : K → A → ℝ → ℝ) : Prop :=
  ∀ k i a z x, a ≤ z → phys k i z < x → x < phys k i a →
    cut k i a (phys k i a - x) ∈ Set.Icc a z ∧
      phys k i (cut k i a (phys k i a - x)) = x

private theorem last_mem {w : Book A K} {margin last : K → ℕ} {phys : K → A → ℝ → ℝ}
    (h : Sound w margin last phys) (k : K) : last k ∈ w.state.chain k := by
  obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp (h.ends k)
  rw [hp]
  simp

theorem made_sound {w : Book A K} {p : A × K} {margin last : K → ℕ}
    {phys : K → A → ℝ → ℝ} {cut : ℝ → ℝ → ℝ} {readSuffix : A → ℝ → ℝ}
    (h : Sound w margin last phys)
    (fresh : ∀ e ∈ w.log, e.pair ≠ p) {z : State A K (w.d+1)}
    (made : markFrom w.state p.2 p.1 (w.target p.1) (margin p.2) cut readSuffix = some z)
    (hv : Valid z phys) (hq : z.score p.1 w.state.next = liftValue (w.target p.1) 0)
    (hm : w.state.next ∈ z.chain p.2) (affords : w.target p.1 ≤ w.state.score p.1 (margin p.2)) :
    Sound (putMark w p z) margin last phys := by
  constructor
  · exact hv
  · exact markFrom_separate made h.separate h.valid
  · intro k
    exact (markFrom_membership made k _).2 (.inl (h.available k))
  · intro k
    exact (markFrom_last made k).trans (h.ends k)
  · intro k i
    change z.score i (last k) < liftValue (w.target i) 0
    rw [markFrom_old_score made i (h.valid.fresh k _ (last_mem h k))]
    exact lift_lt (h.positive k i) _ _
  · intro e he
    change e ∈ ⟨p,some w.state.next⟩ :: w.log at he
    rcases List.mem_cons.mp he with hhead | he
    · subst e
      exact ⟨hm,hq⟩
    · have hold := h.live e he
      cases hr : e.record with
      | none =>
        simp only [Satisfied, hr] at hold ⊢
        change z.score e.pair.1 (margin e.pair.2) < liftValue (w.target e.pair.1) 0
        rw [markFrom_old_score made _ (h.valid.fresh _ _ (h.available e.pair.2))]
        exact lift_lt hold _ _
      | some r =>
        simp only [Satisfied, hr] at hold ⊢
        refine ⟨(markFrom_membership made _ _).2 (.inl hold.1),?_⟩
        change z.score e.pair.1 r = liftValue (w.target e.pair.1) 0
        rw [markFrom_old_score made _ (h.valid.fresh _ _ hold.1)]
        have off : e.pair.1 ≠ p.1 ∨ r ∉ w.state.chain p.2 := by
          by_cases who : e.pair.1 = p.1
          · right
            intro same
            exact (fresh e he) (Prod.ext who (h.separate hold.1 same))
          · exact .inl who
        rw [trimLift_untouched _ _ _ _ _ _ off, hold.2]
  · intro e he someMark
    change e ∈ ⟨p,some w.state.next⟩ :: w.log at he
    rcases List.mem_cons.mp he with hhead | older
    · subst e
      change liftValue (w.target p.1) 0 < z.score p.1 (margin p.2)
      rw [markFrom_old_score made _ (h.valid.fresh _ _ (h.available p.2))]
      exact lift_above_target _ _ _ _ _ (h.available p.2) affords
    · change liftValue (w.target e.pair.1) 0 < z.score e.pair.1 (margin e.pair.2)
      rw [markFrom_old_score made _ (h.valid.fresh _ _ (h.available e.pair.2))]
      exact lift_lt (h.inside e older someMark) _ _
  · apply List.pairwise_cons.mpr
    refine ⟨?_, h.distinct⟩
    intro e he r er equal
    change some w.state.next = some r at er
    have er' : w.state.next = r := Option.some.inj er
    subst r
    have old := h.live e he
    simp only [Satisfied, equal] at old
    exact (Nat.lt_irrefl w.state.next) (h.valid.fresh _ _ old.1)

theorem skip_sound {w : Book A K} {p : A × K} {margin last : K → ℕ}
    {phys : K → A → ℝ → ℝ} (h : Sound w margin last phys)
    (small : w.state.score p.1 (margin p.2) < w.target p.1) :
    Sound (skip w p) margin last phys := by
  refine ⟨h.valid, h.separate, h.available, h.ends, h.positive, ?_, ?_, ?_⟩
  · intro e he
    change e ∈ ⟨p, none⟩ :: w.log at he
    rcases List.mem_cons.mp he with hh | hmem
    · subst e
      exact small
    · exact h.live e hmem
  · intro e he someMark
    change e ∈ ⟨p, none⟩ :: w.log at he
    rcases List.mem_cons.mp he with hh | hmem
    · subst e
      cases someMark
    · exact h.inside e hmem someMark
  · apply List.pairwise_cons.mpr
    constructor
    · intro e he r falseHit
      cases falseHit
    · exact h.distinct

theorem step_ok {w : Book A K} (p : A × K) (margin last : K → ℕ)
    (cut : K → A → ℝ → ℝ → ℝ) (phys : K → A → ℝ → ℝ) (h : Sound w margin last phys)
    (mono : ∀ k i, Antitone (phys k i)) (legal : Legal cut phys)
    (fresh : ∀ e ∈ w.log, e.pair ≠ p) :
    ∃ z, step p margin cut phys w = some z ∧ Sound z margin last phys ∧
      z.log.map Entry.pair = p :: w.log.map Entry.pair := by
  by_cases can : w.target p.1 ≤ w.state.score p.1 (margin p.2)
  · obtain ⟨init, enc⟩ := List.getLast?_eq_some_iff.mp (h.ends p.2)
    obtain ⟨z,made,hv,_,hq,hm⟩ := markFrom_certified p.2 p.1 (w.target p.1)
      (margin p.2) (last p.2) init enc (h.available _) can (h.positive _ _) phys h.valid
      (mono _) (cut p.2 p.1) (legal p.2 p.1)
    exact ⟨putMark w p z, by simp [step,can,made], made_sound h fresh made hv hq hm can, rfl⟩
  · exact ⟨skip w p, by simp [step,can], skip_sound h (lt_of_not_ge can), rfl⟩

theorem run_ok (ps : List (A × K)) (margin last : K → ℕ)
    (cut : K → A → ℝ → ℝ → ℝ) (phys : K → A → ℝ → ℝ)
    (mono : ∀ k i, Antitone (phys k i)) (legal : Legal cut phys)
    (unique : ps.Nodup) (w : Book A K) (h : Sound w margin last phys)
    (fresh : ∀ p ∈ ps, p ∉ w.log.map Entry.pair) :
    ∃ v, run margin cut phys ps w = some v ∧ Sound v margin last phys ∧
      v.log.map Entry.pair = ps.reverse ++ w.log.map Entry.pair := by
  induction ps generalizing w with
  | nil => exact ⟨w, rfl, h, by simp⟩
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.nodup_cons.mp unique
    obtain ⟨z, stepRun, sound, seen⟩ := step_ok p margin last cut phys h mono legal (by
      intro e he ep
      exact fresh p List.mem_cons_self (ep ▸ List.mem_map_of_mem (f := Entry.pair) he))
    obtain ⟨v,vr,vs,vl⟩ := ih hs z sound (by
      intro q hq
      rw [seen]
      intro hmem
      rcases List.mem_cons.mp hmem with eq | prev
      · exact hp (eq ▸ hq)
      · exact fresh q (List.mem_cons_of_mem _ hq) prev)
    exact ⟨v, by simpa [run,stepRun] using vr, vs, by simp [vl,seen]⟩

/-- The two nested loops try every contesting agent on every contested
label. The returned log covers precisely this product, including a skipped
entry for each unaffordable pair. -/
theorem initial_pass {d : ℕ} (s : State A K d) (b : A → Value d)
    (agents : List A) (labels : List K) (da : agents.Nodup) (dk : labels.Nodup)
    (margin last : K → ℕ) (cut : K → A → ℝ → ℝ → ℝ) (phys : K → A → ℝ → ℝ)
    (mono : ∀ k i, Antitone (phys k i)) (legal : Legal cut phys)
    (valid : Valid s phys) (sep : Separate s) (available : ∀ k, margin k ∈ s.chain k)
    (ends : ∀ k, (s.chain k).getLast? = some (last k))
    (positive : ∀ k i, s.score i (last k) < b i) :
    ∃ v, run margin cut phys (agents.product labels) ⟨d,s,b,[]⟩ = some v ∧
      Sound v margin last phys ∧ v.log.map Entry.pair = (agents.product labels).reverse := by
  let w : Book A K := ⟨d,s,b,[]⟩
  have sound : Sound w margin last phys :=
    ⟨valid,sep,available,ends,positive,by simp [w],by simp [w],List.Pairwise.nil⟩
  obtain ⟨v,hr,hv,hl⟩ := run_ok (agents.product labels) margin last cut phys mono legal
    (da.product dk) w sound (by simp [w])
  exact ⟨v,hr,hv,by simpa [w] using hl⟩

end AzizMackenzie.Records.ContestBatch

