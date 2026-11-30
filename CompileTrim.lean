import PhysicalTarget

/-! The query tree implementing a split of an already measured finite-union piece. -/
namespace AzizMackenzie.CompileTrim
open Target
open PhysicalTarget
variable {n k : ℕ}

/-- Give a continuation more height without asking any dummy questions. -/
def liftBy (m : ℕ) : {j : ℕ} → Program n j → Program n (m+j)
  | _, .done a => .done a
  | _, .eval i a b f => .eval i a b fun e => liftBy m (f e)
  | _, .cut i a t f => .cut i a t fun x => liftBy m (f x)

theorem liftBy_ok (p : Profile n) (m : ℕ) {j} (s : Program n j) :
    Verified p s → Verified p (liftBy m s) := by
  induction s with
  | done => exact id
  | eval i a b f ih => exact fun h => ⟨h.1, ih _ h.2⟩
  | cut i a t f ih => exact fun h => ⟨h.1, fun x hx => ih x (h.2 x hx)⟩

private def reserve (m : ℕ) (s : Program n k) : Program n (k+m) :=
  cast (congrArg (Program n) (Nat.add_comm m k)) (liftBy m s)

private theorem cast_ok (p : Profile n) {j l : ℕ} (h : j = l) (s : Program n j) :
    Verified p s → Verified p (cast (congrArg (Program n) h) s) := by
  cases h
  exact id

private theorem reserve_ok (p : Profile n) (m : ℕ) (s : Program n k)
    (h : Verified p s) : Verified p (reserve m s) :=
  cast_ok p (Nat.add_comm m k) _ (liftBy_ok p _ _ h)

/-- Query the observers in order and pass their answers as a single table. -/
def readVector (a b : Point) : (m : ℕ) → (Fin m → Fin n) →
    ((Fin m → ℝ) → Program n k) → Program n (k+m)
  | 0, _, next => next Fin.elim0
  | m+1, who, next => .eval (who 0) a b fun z =>
      readVector a b m (fun j => who j.succ) (fun zs => next (Fin.cons z zs))

theorem readVector_ok (p : Profile n) (a b : Point) (hab : a ≤ b) (m : ℕ)
    (who : Fin m → Fin n) (next : (Fin m → ℝ) → Program n k)
    (h : Verified p (next (fun j => value (p.μ (who j)) a b))) :
    Verified p (readVector a b m who next) := by
  induction m with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → ℝ) = (fun j => value (p.μ (who j)) a b) :=
      funext fun j => j.elim0
    simpa only [readVector, e] using h
  | succ m ih =>
    refine ⟨hab, ih (fun j => who j.succ)
      (fun zs => next (Fin.cons (value (p.μ (who 0)) a b) zs)) ?_⟩
    have e : Fin.cons (value (p.μ (who 0)) a b)
        (fun j : Fin m => value (p.μ (who j.succ)) a b) =
        (fun j => value (p.μ (who j)) a b) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    simpa only [e] using h

/-- Build the first cache on an interval by exactly one evaluation per agent. -/
def readCell (a b : Point) (next : Physical.Cell n → Program n k) : Program n (k+n) :=
  readVector a b n id fun vals => next ⟨(a.val,b.val),vals⟩

theorem readCell_ok (p : Profile n) (a b : Point) (hab : a ≤ b)
    (next : Physical.Cell n → Program n k)
    (post : ∀ c : Physical.Cell n, c.ends = (a.val,b.val) →
      c.Valid (profileVal p) → Verified p (next c)) :
    Verified p (readCell a b next) := by
  apply readVector_ok p a b hab
  apply post _ rfl
  exact ⟨a.property, b.property, hab, fun i => (profile_interval p i hab).symm⟩

private noncomputable def endpoint (x : ℝ) : Point :=
  if h : x ∈ Physical.UnitCake then ⟨x,h⟩ else Target.start

private theorem endpoint_eq (x : ℝ) (hx : x ∈ Physical.UnitCake) :
    (endpoint x).val = x := by simp [endpoint,hx]

private def result (c : Physical.Cell n) (cs : List (Physical.Cell n)) (i : Fin n)
    (t y : ℝ) (v : Fin n → ℝ) : Physical.Result n :=
  ⟨[⟨(c.ends.1, y), v⟩], ⟨(y,c.ends.2), fun j => c.cached j - v j⟩ :: cs,
    .cut i c.ends.1 t y :: List.ofFn (fun j : Fin n => .eval j c.ends.1 y (v j))⟩

/-- The decisions to skip cells or stop at an existing boundary use only
the cache. The remaining branch is one Cut followed by n evaluations. -/
noncomputable def split (i : Fin n) : List (Physical.Cell n) → ℝ →
    (Physical.Result n → Program n k) → Program n (k+(n+1))
  | [], _, next => reserve _ (next ⟨[],[],[]⟩)
  | c :: cs, t, next =>
    if t ≤ 0 then reserve _ (next ⟨[],c :: cs,[]⟩)
    else if c.cached i ≤ t then split i cs (t-c.cached i)
      (fun u => next ⟨c :: u.left, u.right, u.transcript⟩)
    else .cut i (endpoint c.ends.1) t (fun y =>
      readVector (endpoint c.ends.1) y n id (fun vals => next (result c cs i t y.val vals)))

/-- The continuation receives two correct caches, a physical partition, the
exact target, value conservation for every observer, and a transcript of at
most n+1 queries. This is a statement about all replies to the actual tree. -/
theorem split_ok (p : Profile n) (i : Fin n) (xs : List (Physical.Cell n)) (t : ℝ)
    (table : Physical.TableValid (profileVal p) xs) (hn : 0 ≤ t)
    (fits : t ≤ Physical.amount i xs)
    (next : Physical.Result n → Program n k)
    (post : ∀ r, Physical.Certified (profileVal p) i xs t r → Verified p (next r)) :
    Verified p (split i xs t next) := by
  induction xs generalizing t next with
  | nil =>
    have he : t = 0 := le_antisymm fits hn
    subst t
    exact reserve_ok _ _ _ (post _ ⟨table,table,.start [],rfl,fun _ => by simp [Physical.amount],by simp⟩)
  | cons c cs ih =>
    have hc := table c (by simp)
    have hcs : Physical.TableValid (profileVal p) cs :=
      fun d hd => table d (List.mem_cons_of_mem _ hd)
    by_cases hz : t ≤ 0
    · have he : t = 0 := le_antisymm hz hn
      subst t
      simp only [split, le_refl, if_true]
      exact reserve_ok _ _ _ (post _ ⟨by simp [Physical.TableValid],table,.start _,rfl,
        fun _ => by simp [Physical.amount],by simp⟩)
    · by_cases hp : c.cached i ≤ t
      · simp only [split, hz, if_false, hp, if_true]
        have hf : t - c.cached i ≤ Physical.amount i cs := by
          change t ≤ c.cached i + Physical.amount i cs at fits
          linarith
        apply ih _ hcs (sub_nonneg.mpr hp) hf _
        intro r h
        apply post
        refine ⟨?_, h.rightValid, .pass c.ends h.partition, ?_, ?_, h.cost⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl|hd
          · exact hc
          · exact h.leftValid _ hd
        · simp only [Physical.amount, h.target]
          ring
        · intro j
          simp only [Physical.amount]
          rw [add_assoc, h.conserve]
      · simp only [split, hz, if_false, hp]
        let a := endpoint c.ends.1
        let b := endpoint c.ends.2
        have ha : a.val = c.ends.1 := endpoint_eq _ hc.left
        have hb : b.val = c.ends.2 := endpoint_eq _ hc.right
        have hab : a ≤ b := show a.val ≤ b.val by rw [ha,hb]; exact hc.order
        have hi : t < (profileVal p i).mass a.val b.val := by
          rw [ha,hb,←hc.values]
          exact lt_of_not_ge hp
        obtain ⟨y0,_,h0⟩ := p.divisible i a b hab t hn
          ((hi.trans_eq (profile_interval p i hab)).le)
        refine ⟨⟨_, h0⟩, ?_⟩
        intro y hy
        obtain ⟨hay,hyv⟩ := (answers_iff p i a y t).mp hy
        have hyb : y.val ≤ b.val := by
          by_contra! h
          have hm := (profileVal p i).monotone b.property y.property h.le
          unfold Physical.Valuation.mass at hyv hi
          linarith
        apply readVector_ok _ _ _ hy.1
        let vals (j : Fin n) := value (p.μ j) a y
        have hv (j : Fin n) : vals j = (profileVal p j).mass c.ends.1 y.val := by
          rw [← ha]
          exact (profile_interval p j hy.1).symm
        have hl : (⟨(c.ends.1,y.val),vals⟩ : Physical.Cell n).Valid (profileVal p) :=
          ⟨hc.left,y.property,ha ▸ hay,hv⟩
        have hr : (⟨(y.val,c.ends.2), fun j => c.cached j - vals j⟩ :
              Physical.Cell n).Valid (profileVal p) := by
          refine ⟨y.property,hc.right,hb ▸ hyb,?_⟩
          intro j
          change c.cached j - vals j = _
          rw [hc.values, hv]
          unfold Physical.Valuation.mass
          ring
        change Verified p (next (result c cs i t y.val vals))
        apply post
        refine ⟨?_,?_,.inside _ _ _ _ (ha ▸ hay) (hb ▸ hyb),?_,?_, by simp [result]⟩
        · intro d hd
          exact List.mem_singleton.mp hd ▸ hl
        · intro d hd
          rcases List.mem_cons.mp hd with rfl|hd
          · exact hr
          · exact hcs d hd
        · change vals i + 0 = t
          rw [add_zero, hv, ← ha]
          exact hyv
        · intro j
          change vals j + 0 + (c.cached j - vals j + Physical.amount j cs) =
            c.cached j + Physical.amount j cs
          ring

/-- Implement a SubCore suffix trim by removing its cached complementary
prefix. The retained suffix has the exact requested value. -/
theorem trim_ok (p : Profile n) (i : Fin n) (xs : List (Physical.Cell n)) (b : ℝ)
    (table : Physical.TableValid (profileVal p) xs) (hb : 0 ≤ b)
    (fit : b ≤ Physical.amount i xs) (next : Physical.Result n → Program n k)
    (post : ∀ r, Physical.Certified (profileVal p) i xs (Physical.amount i xs - b) r →
        Physical.amount i r.right = b → Verified p (next r)) :
    Verified p (split i xs (Physical.amount i xs - b) next) := by
  apply split_ok p i xs _ table (sub_nonneg.mpr fit) (sub_le_self _ hb)
  intro r cert
  apply post r cert
  rw [cert.suffix_value]
  ring

end AzizMackenzie.CompileTrim
