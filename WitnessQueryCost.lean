import RelativeCosts

/-! Lower bounds for the literal physical query constructors. No promise
on a continuation, a cut's chosen reply, or an evaluation reply is used. -/
namespace AzizMackenzie.WitnessCost
open Target

def Pays {n : ℕ} : (q : ℕ) → {k : ℕ} → Program n k → Prop
  | 0,_,_ => True
  | q+1,_,.done _ => False
  | q+1,_,.cut _ _ _ next => ∀ x, Pays q (next x)
  | q+1,_,.eval _ _ _ next => ∀ x, Pays q (next x)

theorem charged {n k u a} {p : Profile n} {tree : Program n k} (r : Runs p tree u a) :
    ∀ q, Pays q tree → q≤u := by
  induction r with
  | done => intro q; cases q <;> simp [Pays]
  | eval valid tail ih =>
    intro q; cases q with
    | zero => simp
    | succ q => exact fun h => Nat.succ_le_succ (ih q (h _))
  | cut valid tail ih =>
    intro q; cases q with
    | zero => simp
    | succ q => exact fun h => Nat.succ_le_succ (ih q (h _))

theorem read_pays {n k} (a b : Point) (q m : ℕ) (who : Fin m → Fin n)
    (next : (Fin m → ℝ) → Program n k) (later : ∀ x, Pays q (next x)) :
    Pays (q+m) (CompileTrim.readVector a b m who next) := by
  induction m with
  | zero => exact later _
  | succ m ih =>
    intro x
    exact ih _ _ (fun _ => later _)

theorem strict_suffix {n k} (a : Fin n) (c : Physical.Cell n) (t : ℝ) (lo : 0<t) (hi : t<c.cached a)
    (q : ℕ) (next : ℝ → (Fin n → ℝ) → Program n k) (later : ∀ x y, Pays q (next x y)) :
    Pays (q+(n+1)) (SuffixCut.run a [c] t next) := by
  simp only [SuffixCut.run,Physical.amount,add_zero,CompileTrim.split,
    if_neg (not_le.mpr (sub_pos.mpr hi)),if_neg (show ¬c.cached a≤c.cached a-t by linarith)]
  intro x
  exact read_pays _ _ _ _ _ _ (fun _ => later _ _)

theorem lift_pays {n k} (u q : ℕ) (p : Program n k) :
    Pays q (CompileTrim.liftBy u p) ↔ Pays q p := by
  induction p generalizing q with
  | done => cases q <;> rfl
  | eval _ _ _ _ ih => cases q with
    | zero => rfl
    | succ q => exact forall_congr' (fun x => ih x q)
  | cut _ _ _ _ ih => cases q with
    | zero => rfl
    | succ q => exact forall_congr' (fun x => ih x q)

theorem spare_pays {n k l} (le : k≤l) (q : ℕ) (p : Program n k) :
    Pays q (SubCoreMachine.spare le p) ↔ Pays q p := by
  have tr {i j} (e : i=j) (p : Program n i) :
      Pays q (cast (congrArg (Program n) e) p) ↔ Pays q p := by cases e; rfl
  exact (tr (Nat.sub_add_cancel le) _).trans (lift_pays _ _ _)

end AzizMackenzie.WitnessCost
