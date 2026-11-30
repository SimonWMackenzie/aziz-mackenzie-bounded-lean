import SubCoreAdmission

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

def zeroScalar : Scalar := ⟨0,zeroValue 0⟩

@[simp] theorem zero_read (d : ℕ) : zeroScalar.read d = zeroValue d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Scalar.read_succ _ (Nat.zero_le _),ih]; rfl

theorem Configuration.grow {v : Profile n} {tables} {w y : World n} {f T}
    (cfg : Configuration v tables w f) (c : Changes T w y)
    (valid : Valid y.records (RecordQuery.physical v tables)) (separate : Separate y.records)
    (ends : ∀ k, (y.records.chain k).getLast? = some (2*k.val+1))
    (empty : ∀ (k : Id n) a, y.records.score a (2*k.val+1) = zeroValue y.d) :
    Configuration v tables y f := by
  refine ⟨valid,separate,ends,empty,fun k => c.names _ _ (cfg.marginNames k),?_,
    fun a => (cfg.dims a).trans c.dimension⟩
  intro k hk a
  have lt : (Quantity.scalar zeroScalar).read w < (Quantity.entry a k (f.margin k)).read w := by
    change zeroScalar.read w.d < w.records.score a (f.margin k)
    rw [zero_read]
    exact cfg.positive k hk a
  have new := c.strict (.scalar zeroScalar) (.entry a k (f.margin k)) (Nat.zero_le _) (cfg.marginNames _) lt
  change zeroScalar.read y.d < y.records.score a (f.margin k) at new
  simpa using new

theorem Configuration.owners {v : Profile n} {tables} {w : World n} {f}
    (cfg : Configuration v tables w f) (xs : List (Hand n))
    (named : ∀ h ∈ xs, h.record ∈ w.records.chain h.label)
    (positive : ∀ h ∈ xs, zeroValue w.d < w.records.score h.agent h.record) :
    Configuration v tables (owners w xs) f := by
  apply cfg.grow (owners_changes w xs cfg.separate named) (cfg.valid.own _ _) (cfg.separate.refine _) cfg.ends
  intro k i
  have miss : xs.find? (·.record == 2*k.val+1) = none := by
    apply List.find?_eq_none.mpr
    intro q hq test
    have same : q.record = 2*k.val+1 := by simpa using test
    have lt := positive q hq
    rw [same,cfg.zero] at lt
    exact (lt_irrefl _ lt)
  change liftValue (w.records.score i (2*k.val+1)) _ = liftValue (zeroValue w.d) 0
  rw [cfg.zero]
  congr 1
  classical
  by_cases active : hasAgent xs i = true <;> simp [Ownership.coordinate,miss,active]

theorem Configuration.pass {v : Profile n} {tables} {f : Call n} {w z : Book n}
    (cfg : Configuration v tables (bookWorld w) f) {m ps}
    (hist : ContestQuery.Pass (RecordQuery.physical v tables) m ps w z)
    (pos : ∀ i, zeroValue w.d < w.target i) :
    Configuration v tables (bookWorld z) f := by
  induction hist with
  | nil => exact cfg
  | @cons pair ps w y z head tail ih =>
    have visited := single_mark_changes head cfg.valid cfg.separate
    cases head with
    | skip => exact ih cfg pos
    | @place cut state made can kept =>
      apply ih
      · apply cfg.grow visited.1 kept visited.2.2
        · intro k
          exact (markFrom_last made k).trans (cfg.ends k)
        · intro k i
          obtain ⟨prior,repr⟩ := List.getLast?_eq_some_iff.mp (cfg.ends k)
          have member : 2*k.val+1 ∈ w.state.chain k := by rw [show w.state.chain k = _ from repr]; simp
          have dim : w.state.score pair.1 (2*k.val+1) ≠ w.target pair.1 :=
            (show w.state.score pair.1 (2*k.val+1) = zeroValue w.d from cfg.zero k _).trans_lt
              (pos pair.1) |>.ne
          change state.score i (2*k.val+1) = liftValue (zeroValue w.d) 0
          rw [markFrom_old_score made i (cfg.valid.fresh _ _ member)]
          have zi : w.state.score i (2*k.val+1) = zeroValue w.d := cfg.zero k i
          simp [trimLift,State.refine,trimBonus,dim,zi]
      · exact fun i => lift_lt (pos i) _ _

end AzizMackenzie.SubCoreMachine
