import SubCoreMachine

/-! The quantities compared across a recursive call, with the record label
retained as part of the witness that its old value is available. -/
namespace AzizMackenzie.SubCoreMachine

open Records
variable {n : ℕ}

inductive Quantity (n : ℕ) where
  | scalar (s : Scalar)
  | entry (who label : Id n) (record : ℕ)

def Quantity.known (q : Quantity n) (w : World n) : Prop :=
  match q with
  | .scalar s => s.d ≤ w.d
  | .entry _ k r => r ∈ w.records.chain k

def Quantity.read (q : Quantity n) (w : World n) : Value w.d :=
  match q with
  | .scalar s => s.read w.d
  | .entry i _ r => w.records.score i r

def Quantity.fixed (q : Quantity n) (touch : Id n → Id n → Prop) : Prop :=
  match q with
  | .scalar _ => True
  | .entry i k _ => ¬ touch i k

structure Changes (touch : Id n → Id n → Prop) (w y : World n) : Prop where
  dimension : w.d ≤ y.d
  names : ∀ k r, r ∈ w.records.chain k → r ∈ y.records.chain k
  ends : ∀ k r, r ∈ w.records.chain k → y.records.endpoint r = w.records.endpoint r
  strict : ∀ q t : Quantity n, q.known w → t.known w → q.read w < t.read w → q.read y < t.read y
  frozen : ∀ q t : Quantity n, q.known w → t.known w →
    q.fixed touch → t.fixed touch → q.read w = t.read w → q.read y = t.read y

theorem Changes.known {T : Id n → Id n → Prop} {w y} (c : Changes T w y) (q : Quantity n)
    (hq : q.known w) : q.known y := by
  cases q with
  | scalar s => exact hq.trans c.dimension
  | entry i k r => exact c.names k r hq

theorem Changes.refl (T : Id n → Id n → Prop) (w : World n) : Changes T w w :=
  ⟨le_rfl,fun _ _ => id,fun _ _ _ => rfl,fun _ _ _ _ => id,fun _ _ _ _ _ _ => id⟩

theorem Changes.trans {T : Id n → Id n → Prop} {x y z} (h : Changes T x y)
    (g : Changes T y z) : Changes T x z := by
  refine ⟨h.dimension.trans g.dimension,fun k r m => g.names k r (h.names k r m),
    fun k r m => (g.ends k r (h.names k r m)).trans (h.ends k r m),?_,?_⟩
  · intro p q hp hq lt
    exact g.strict p q (h.known p hp) (h.known q hq) (h.strict p q hp hq lt)
  · intro p q hp hq fp fq eq
    exact g.frozen p q (h.known p hp) (h.known q hq) fp fq (h.frozen p q hp hq fp fq eq)

theorem Changes.widen {T U : Id n → Id n → Prop} {w y} (h : Changes T w y)
    (more : ∀ i k, T i k → U i k) : Changes U w y := by
  have less (p : Quantity n) (hz : p.fixed U) : p.fixed T := by
    cases p with
    | scalar => trivial
    | entry i k r => exact fun hit => hz (more i k hit)
  exact { h with frozen := fun p q hp hq f g => h.frozen p q hp hq (less p f) (less q g) }

/-- The primitive certificate needs just one new coordinate on each old
entry. The coefficient may differ between every observer/record pair. -/
theorem one_change (T : Id n → Id n → Prop) (w : World n)
    (t : State (Id n) (Id n) (w.d+1)) (bonus : Id n → ℕ → ℚ)
    (keep : ∀ k r, r ∈ w.records.chain k → r ∈ t.chain k)
    (ends : ∀ k r, r ∈ w.records.chain k → t.endpoint r = w.records.endpoint r)
    (old : ∀ i k r, r ∈ w.records.chain k →
      t.score i r = liftValue (w.records.score i r) (bonus i r))
    (off : ∀ i k r, r ∈ w.records.chain k → ¬ T i k → bonus i r = 0) :
    Changes T w ⟨w.d+1,t⟩ := by
  let coeff : Quantity n → ℚ
    | .scalar _ => 0
    | .entry i _ r => bonus i r
  have raised (q : Quantity n) (known : q.known w) :
      q.read ⟨w.d+1,t⟩ = liftValue (q.read w) (coeff q) := by
    cases q with
    | scalar s => exact s.read_succ known
    | entry i k r => exact old i k r known
  have zero (q : Quantity n) (known : q.known w) (fixed : q.fixed T) : coeff q = 0 := by
    cases q with
    | scalar => rfl
    | entry i k r => exact off i k r known fixed
  refine ⟨Nat.le_succ _,keep,ends,?_,?_⟩
  · intro q p hq hp less
    rw [raised q hq,raised p hp]
    exact lift_lt less _ _
  · intro q p hq hp fq fp eq
    rw [raised q hq,raised p hp,zero q hq fq,zero p hp fp,eq]

def bookWorld (w : Book n) : World n := ⟨w.d,w.state⟩

theorem single_mark_changes {phys margin} {p : Id n × Id n} {w z : Book n}
    (tr : ContestQuery.Transition phys margin p w z) (v : Valid w.state phys) (s : Separate w.state) :
    Changes (fun i k => i = p.1 ∧ k = p.2) (bookWorld w) (bookWorld z) ∧
      Valid z.state phys ∧ Separate z.state := by
  cases tr with
  | skip => exact ⟨Changes.refl _ _,v,s⟩
  | @place cut madeState made can valid =>
    refine ⟨?_,valid,markFrom_separate made s v⟩
    apply one_change (fun i k => i = p.1 ∧ k = p.2) (bookWorld w) madeState
      (trimBonus w.state p.2 p.1 (w.target p.1))
    · intro k r hr
      exact (markFrom_membership made k r).mpr (.inl hr)
    · intro k r hr
      obtain ⟨pre,u,l,post,x,Q,_,rfl⟩ := markFrom_shape made
      exact insert_endpoint_old (s:=trimLift w.state p.2 p.1 (w.target p.1)) (v.fresh k r hr)
    · intro i k r hr
      exact markFrom_old_score made i (v.fresh k r hr)
    · intro i k r hr untouch
      classical
      by_cases agent : i = p.1
      · have off : r ∉ w.state.chain p.2 := fun hm => untouch ⟨agent,s hr hm⟩
        simp [trimBonus,off]
      · simp [trimBonus,agent]

theorem pass_changes {phys margin} {ps : List (Id n × Id n)} {w z : Book n}
    (tr : ContestQuery.Pass phys margin ps w z) (v : Valid w.state phys) (s : Separate w.state) :
    Changes (fun i k => (i,k) ∈ ps) (bookWorld w) (bookWorld z) := by
  induction tr with
  | nil => exact Changes.refl _ _
  | @cons p ps w y z head tail ih =>
    obtain ⟨one,vy,sy⟩ := single_mark_changes head v s
    have first := one.widen (U:=fun i k => (i,k) ∈ p::ps) (by
      rintro i k ⟨rfl,rfl⟩
      exact List.mem_cons_self)
    exact first.trans ((ih vy sy).widen (fun _ _ h => List.mem_cons_of_mem _ h))

theorem owners_changes (w : World n) (xs : List (Hand n)) (sep : Separate w.records)
    (named : ∀ h ∈ xs, h.record ∈ w.records.chain h.label) :
    Changes (fun i k => hasAgent xs i = true ∧ occupied xs k = true) w (owners w xs) := by
  let active := fun i => hasAgent xs i = true
  let owner := fun r => (xs.find? (·.record == r)).map Hand.agent
  apply one_change _ _ _ (Ownership.coordinate active owner)
  · exact fun _ _ => id
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ _ => rfl
  · intro i k r hr outside
    classical
    by_cases hi : active i
    · have empty : xs.find? (·.record == r) = none := by
        apply List.find?_eq_none.mpr
        intro hand held hit
        have same : hand.record = r := by simpa using hit
        have left : r ∈ w.records.chain hand.label := same ▸ named hand held
        have label : hand.label = k := sep left hr
        exact outside ⟨hi, List.any_eq_true.mpr ⟨_,held,by simpa using label⟩⟩
      simp [Ownership.coordinate,active,owner,empty]
    · simp [Ownership.coordinate,hi]

end AzizMackenzie.SubCoreMachine
