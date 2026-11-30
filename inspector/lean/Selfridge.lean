import SelfridgeQueries

/-! Selfridge--Conway as an 18-query decision tree. The first cutter is 0,
the trimmer 1 and the first chooser 2. No operation reads the valuation
profile directly. -/

namespace AzizMackenzie.Selfridge
open AzizMackenzie.Target

inductive Pick
  | first | second | third
  deriving DecidableEq

noncomputable def best (v : Three ℝ) : Pick :=
  if v.second ≤ v.first ∧ v.third ≤ v.first then .first
  else if v.third ≤ v.second then .second else .third

theorem best_spec (v : Three ℝ) :
    match best v with
    | .first => v.second ≤ v.first ∧ v.third ≤ v.first
    | .second => v.first ≤ v.second ∧ v.third ≤ v.second
    | .third => v.first ≤ v.third ∧ v.second ≤ v.third := by
  unfold best
  split_ifs <;> simp_all <;> rcases lt_or_ge v.first v.second <;> grind

/-- Physical blocks ordered by their base recipient's role: 0, the holder
of the trimmed main piece, then the divider of the surplus. -/
def byRole {α : Type*} (holder : Fin 3) (xs : Three α) (j : Fin 3) : α :=
  if j = 0 then xs.first else if j = holder then xs.second else xs.third

def mainByRole (pick : Pick) (labels : Three Block) : Three Block :=
  match pick with
  | .first | .second => ⟨labels.third, labels.first, labels.second⟩
  | .third => ⟨labels.second, labels.first, labels.third⟩

def Pick.holder : Pick → Fin 3
  | .first => 2
  | .second | .third => 1

def Pick.divider : Pick → Fin 3
  | .first => 1
  | .second | .third => 2

noncomputable def shareSurplus (pick : Pick) (main : Three Block) (surplus : Block) :
    Program 3 8 :=
  thirds pick.divider surplus fun scraps =>
  readThree pick.holder scraps fun holderValues =>
  let ordered := (descending holderValues).apply scraps
  .eval 0 ordered.second.a ordered.second.b fun x =>
  .eval 0 ordered.third.a ordered.third.b fun y =>
  let awarded := if y ≤ x then (⟨ordered.second, ordered.first, ordered.third⟩ : Three Block)
    else ⟨ordered.third, ordered.first, ordered.second⟩
  .done fun j => [(byRole pick.holder main j).cell, (byRole pick.holder awarded j).cell]

noncomputable def threeAgent : Program 3 18 :=
  thirds 0 Block.whole fun original =>
  readThree 1 original fun trimmerValues =>
  let order := descending trimmerValues
  let ranked := order.apply original
  let target := (order.apply trimmerValues).second
  boundedCut 1 ranked.first target fun x =>
  let labels := (⟨ranked.first.left x, ranked.second, ranked.third⟩ : Three Block)
  readThree 2 labels fun chooserValues =>
  let pick := best chooserValues
  shareSurplus pick (mainByRole pick labels) (ranked.first.right x)

end AzizMackenzie.Selfridge

