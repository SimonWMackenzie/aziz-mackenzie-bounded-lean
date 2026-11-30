import SubCoreSemantics

namespace AzizMackenzie.SubCoreMachine
open Target

theorem Safe.weaken {n : ℕ} {R : Type} {v : Profile n} {t} {P Q : R → Prop} {x : Script n R}
    (h : Safe v t P x) (post : ∀ z, P z → Q z) : Safe v t Q x := by
  induction h with
  | ok h => exact .ok (post _ h)
  | mark last nd good new rest ih => exact .mark last nd good new ih

end AzizMackenzie.SubCoreMachine

