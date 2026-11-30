import SubCoreFinish
import SubCoreSemantics

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

structure Progress (v : Profile n) (tables : Id n → SuffixCut.Table n) (start : World n)
    (f : Call n) (handled : List (Id n)) (y : Reply n) : Prop where
  config : Configuration v tables y.world f
  changes : Changes (fun i k => i ∈ handled ∧ k ∈ f.labels) start y.world
  feasible : Feasible y.world f
  good : Good y.world f y.hands
  roster : Represents y.hands handled
  whole : handled ≠ [] → ∃ h ∈ y.hands, h.record = f.margin h.label

theorem Progress.start {v : Profile n} {t w f} (c : Configuration v t w f) (fe : Feasible w f) :
    Progress v t w f [] ⟨w,[]⟩ := ⟨c,Changes.refl _ _,fe,good_nil _ _,.nil,fun h => (h rfl).elim⟩

theorem uncontested_stage {v : Profile n} {t start f done y} (prev : Progress v t start f done y)
    (cfg : Configuration v t start f) (feasible : Feasible start f)
    (child : Run n) (i : Id n) (member : i ∈ f.agents) (new : i ∉ done)
    {k} (atLaunch : favorite start i f.margin f.labels = some k) (free : occupied y.hands k = false) :
    Safe v t (Progress v t start f (done++[i])) (stage child start f y.world y.hands i) := by
  have hasInput : f.labels ≠ [] := by
    intro nil
    simp [nil,favorite] at atLaunch
  obtain ⟨allowed,best,meets⟩ := launch_favorite v t cfg prev.changes i
    (fun _ => fun active => new active.1) (feasible.affordable cfg hasInput member) atLaunch
  have fresh : i ∉ y.hands.map Hand.agent := fun h => new (prev.roster.mem_iff.mp h)
  have named := prev.config.marginNames k
  rw [stage,atLaunch]
  simp only [free,Bool.not_false,Bool.true_eq,if_true]
  apply Safe.ok
  refine ⟨prev.config,prev.changes.widen (fun a l h => ⟨List.mem_append_left _ h.1,h.2⟩),
    prev.feasible,add_free prev.good fresh free allowed named meets best,prev.roster.extend _,?_⟩
  exact fun _ => ⟨_,List.mem_cons_self,rfl⟩

/-- The induction hypothesis consumed by a recursive instruction, on
strictly fewer agents than its parent. -/
def MeetsCall (v : Profile n) (tables : Id n → SuffixCut.Table n) (child : Run n)
    (limit : ℕ) : Prop :=
  ∀ w f, f.agents.length < limit → f.agents.length ≤ f.labels.length →
    f.agents.Nodup → f.labels.Nodup → Configuration v tables w f → Feasible w f →
    Safe v tables (Progress v tables w f f.agents) (child w f)

end AzizMackenzie.SubCoreMachine
