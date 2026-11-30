import MainState

namespace AzizMackenzie.MainSchedule
open Target Physical Main ResidueLift ExtractionMarks MeasuredExits Set MeasureTheory

/-- Uniformly charge at most k measured Core calls above the continuation. -/
def height (c b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => height c b k+c

theorem height_eq (c b k : ℕ) : height c b k = b+k*c := by
  induction k with
  | zero => simp [height]
  | succ k ih => simp [height,ih,Nat.succ_mul,Nat.add_assoc]

/-- Choose the least-used cutter in cyclic original agent order. -/
def cyclic {n : ℕ} (hn : 0 < n) (t : ℕ) : Fin n := ⟨t % n, Nat.mod_lt _ hn⟩

/-- Snapshot generation returns the actual table vector from every call
in chronological order, separately from the state after all calls. -/
noncomputable def generate {n c b} (core : Core n c) (pos : 0<n) (first : ℕ) (s : State n) :
    (k : ℕ) → (Bases k n → State n → Program n b) → Program n (height c b k)
  | 0, next => next Fin.elim0 s
  | k+1, next => core.ask (cyclic pos first) s.remaining fun out =>
    generate core pos (first+1) (s.add out) k (fun rest after => next (Fin.cons out.assigned rest) after)

inductive Generated {n : ℕ} (v : Profile n) (hn : 0<n) :
    (first : ℕ) → (s : State n) → (k : ℕ) → Bases k n → State n → Prop
  | nil (first s) : Generated v hn first s 0 Fin.elim0 s
  | step {first s k a b t} (call : Local v (cyclic hn first) s.remaining a)
      (rest : Generated v hn (first+1) (s.add a) k b t) :
      Generated v hn first s (k+1) (Fin.cons a.assigned b) t

theorem generate_ok {n c b} (v : Profile n) (core : Core n c) (truth : Honest v core)
    (pos : 0<n) (first : ℕ) (s : State n) {W} (hs : Good v W s) (k : ℕ)
    (next : Bases k n → State n → Program n b)
    (post : ∀ base after, Generated v pos first s k base after → Good v W after → Verified v (next base after)) :
    Verified v (generate core pos first s k next) := by
  induction k generalizing first s with
  | zero => exact post _ _ (.nil _ _) hs
  | succ k ih =>
    apply truth _ _ hs.rest
    intro a valid
    apply ih _ _ (good_add _ hs valid)
    intro bas after calls cert
    exact post _ _ (.step valid calls) cert

structure Frame (n : ℕ) extends State n where
  later : List (Fin n → Table n)

def Frame.seal {n} (s : State n) : Frame n := ⟨s,[]⟩
noncomputable def Frame.coreStep {n} (frame : Frame n) (out : Answer n) : Frame n :=
  ⟨frame.toState.add out, out.assigned :: frame.later⟩
def Frame.replace {n} (frame : Frame n) (rs : Table n) : Frame n :=
  {frame with remaining := rs}

noncomputable def Frame.permanent {n} (frame : Frame n) : Allocation n :=
  fun i => frame.later.reverse.flatMap (fun row => asCells (row i))

@[simp] theorem sealed_permanent {n} (s : State n) (i : Fin n) :
    (Frame.seal s).permanent i = [] := rfl

theorem permanent_add {n} (frame : Frame n) (out : Answer n) (i : Fin n) :
    (frame.coreStep out).permanent i = frame.permanent i ++ asCells (out.assigned i) := by
  simp [Frame.permanent,Frame.coreStep]

noncomputable def sweep {n c b} (core : Core n c) (cutters : List (Fin n))
    (x : Frame n) (next : Frame n → Program n b) : Program n (height c b cutters.length) :=
  match cutters with
  | [] => next x
  | i::is => core.ask i x.remaining fun out => sweep core is (x.coreStep out) next

inductive Steps {n} (v : Profile n) : List (Fin n) → Frame n → Frame n → Prop
  | nil (x) : Steps v [] x x
  | cons {i is x a y} (ok : Local v i x.remaining a) (rest : Steps v is (x.coreStep a) y) :
      Steps v (i::is) x y

theorem sweep_ok {n c b} (v : Profile n) (core : Core n c) (truth : Honest v core)
    (cutters : List (Fin n)) (x : Frame n) {W} (hx : Good v W x.toState)
    (next : Frame n → Program n b)
    (post : ∀ y, Steps v cutters x y → Good v W y.toState → Verified v (next y)) :
    Verified v (sweep core cutters x next) := by
  induction cutters generalizing x with
  | nil => exact post x (.nil x) hx
  | cons i is ih =>
    apply truth _ _ hx.rest
    intro a ok
    apply ih _ (good_add _ hx ok)
    intro y s hy
    exact post y (.cons ok s) hy

theorem Steps.mono {n} {v : Profile n} {cs x y} (h : Steps v cs x y) (i : Fin n) :
    amount i y.remaining ≤ amount i x.remaining := by
  induction h with
  | nil => exact le_rfl
  | cons ok rest ih => exact ih.trans (ok.smaller i)

theorem Steps.block {n} {v : Profile n} (i : Fin n) (q : ℕ) {x y}
    (hn : 2 ≤ n) (h : Steps v (List.replicate q i) x y) :
    amount i y.remaining ≤ (1-2/(n:ℝ))^q * amount i x.remaining := by
  have base : 0 ≤ 1-2/(n:ℝ) := by
    have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have two : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg,div_le_iff₀ pos]; simpa
  induction q generalizing x with
  | zero => cases h; simp
  | succ q ih =>
    rw [List.replicate_succ] at h
    cases h with
    | cons ok tail =>
      calc
        _ ≤ (1-2/(n:ℝ))^q * _ := ih tail
        _ ≤ (1-2/(n:ℝ))^q * ((1-2/(n:ℝ))*amount i x.remaining) :=
          mul_le_mul_of_nonneg_left ok.shrinks (pow_nonneg base _)
        _ = _ := by rw [pow_succ]; ring

def Trail {n} (v : Profile n) (x y : Frame n) : Prop := ∃ cs, Steps v cs x y

theorem Trail.refl {n} (v : Profile n) (x : Frame n) : Trail v x x := ⟨[],.nil x⟩

theorem Steps.concat {n} {v : Profile n} {a b x y z} (l : Steps v a x y) (r : Steps v b y z) :
    Steps v (a++b) x z := by
  induction l with
  | nil => exact r
  | cons ok rest ih => exact .cons ok (ih r)

theorem Trail.trans {n} {v : Profile n} {x y z : Frame n} (l : Trail v x y) (r : Trail v y z) :
    Trail v x z := by
  obtain ⟨a,p⟩ := l
  obtain ⟨b,q⟩ := r
  exact ⟨a++b,p.concat q⟩

end AzizMackenzie.MainSchedule

