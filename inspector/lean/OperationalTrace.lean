import OperationalCost
namespace AzizMackenzie.OperationalCost
open Target QueryPost
variable {n : ℕ}

private theorem keep {v : Profile n} {k q a} {p : Program n k} (r : Runs v p q a) :
    ∀ m, q ≤ m → Runs v (limit m p) q a := by
  induction r with
  | done => intro m l; cases m <;> exact .done _
  | eval h tail ih =>
    intro m le
    cases m with
    | zero => omega
    | succ m => exact .eval h (ih m (Nat.le_of_succ_le_succ le))
  | cut h tail ih =>
    intro m le
    cases m with
    | zero => omega
    | succ m => exact .cut h (ih m (Nat.le_of_succ_le_succ le))

private theorem relay_done (v : Profile n) {a d k l q} : Runs v (.done (k:=k) d) q a → Runs v (.done (k:=l) d) q a := by
  intro r; cases r; exact .done _

theorem limit_iff (Q : Terminal) (v : Profile n) {k} (p : Program n k) (good : Accepts Q v p) (m : ℕ)
    (bound : ∀ q a, Runs v p q a → q ≤ m) (q a) :
    Runs v (limit m p) q a ↔ Runs v p q a := by
  refine ⟨?_,fun r => keep r m (bound _ _ r)⟩
  induction p generalizing q a m with
  | done d => cases m <;> exact relay_done v
  | eval i x y f ih =>
    have tailBound : ∀ j r, Runs v (f (value (v.μ i) x y)) j r → j+1 ≤ m :=
      fun j r path => bound _ _ (.eval good.1 path)
    cases m with
    | zero =>
      obtain ⟨j,r,pth⟩ := QueryPost.exists_run good.2
      exact False.elim (by have := tailBound j r pth; omega)
    | succ m =>
      intro path
      change Runs v (.eval i x y fun a => limit m (f a)) q a at path
      cases path with
      | eval legal tail =>
        exact .eval legal (ih _ good.2 m (fun j r h => Nat.le_of_succ_le_succ (tailBound _ _ h)) _ _ tail)
  | cut i x t f ih =>
    have tailBound : ∀ y, Answers (v.μ i) x t y → ∀ j r, Runs v (f y) j r → j+1 ≤ m :=
      fun y hy j r path => bound _ _ (.cut hy path)
    cases m with
    | zero =>
      obtain ⟨y,hy⟩ := good.1
      obtain ⟨j,r,pth⟩ := QueryPost.exists_run (good.2 y hy)
      exact False.elim (by have := tailBound y hy j r pth; omega)
    | succ m =>
      intro path
      change Runs v (.cut i x t fun a => limit m (f a)) q a at path
      cases path with
      | cut legal tail =>
        exact .cut legal (ih _ (good.2 _ legal) m (fun j r h => Nat.le_of_succ_le_succ (tailBound _ legal _ _ h)) _ _ tail)

theorem fitted_iff (Q : Terminal) (v : Profile n) (two : 2≤n) {F b} (bound : Actual n F)
    (i : Fin n) (t : Fin n → SuffixCut.Table n)
    (valid : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (t k))
    (ord : ∀ k, IntervalLists.Ordered ((t k).map Physical.Cell.ends)) (labels : Labels i t)
    (bad : SubCoreMachine.Failure → Program n b) (next : SubCoreMachine.Reply n → Program n b)
    (post : ∀ r, SubCoreMachine.Progress v t ⟨0,RootMeasured.initial t⟩
      (SubCoreMachine.rootRequest i) (SubCoreMachine.rootRequest i).agents r → Accepts Q v (next r)) (q a) :
    Runs v (fitted F i t bad next) q a ↔ Runs v (raw i t bad next) q a :=
  limit_iff Q v _ (raw_ok Q v two i t valid ord bad next post) _ (bound v i t valid ord labels b bad next) q a

end AzizMackenzie.OperationalCost


