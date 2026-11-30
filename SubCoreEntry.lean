import SubCorePhysical
import SubCoreGood
import SubCoreChanges

namespace AzizMackenzie.SubCoreMachine
open Records Target
variable {n : ℕ}

/-- Empty records keep zero in every agent's coordinates. Each available
whole piece is strictly better, even when physically empty. -/
structure Configuration (v : Profile n) (tables : Id n → SuffixCut.Table n)
    (w : World n) (f : Call n) : Prop where
  valid : Valid w.records (RecordQuery.physical v tables)
  separate : Separate w.records
  ends : ∀ k, (w.records.chain k).getLast? = some (2*k.val+1)
  zero : ∀ (k : Id n) i, w.records.score i (2*k.val+1) = zeroValue w.d
  marginNames : ∀ k, f.margin k ∈ w.records.chain k
  positive : ∀ k ∈ f.labels, ∀ a, zeroValue w.d < w.records.score a (f.margin k)
  dims : ∀ a, (f.benchmark a).d ≤ w.d

theorem initial_configuration (v : Profile n) (cutter : Id n)
    (tables : Id n → SuffixCut.Table n)
    (valid : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (ord : ∀ k, IntervalLists.Ordered ((tables k).map Physical.Cell.ends)) :
    Configuration v tables ⟨0,RootMeasured.initial tables⟩ (rootRequest cutter) := by
  obtain ⟨correct, distinct⟩ := RootMeasured.initialize_valid v tables valid ord
  have iz (k i : Id n) : (RootMeasured.initial tables).score i (2*k.val+1) = zeroValue 0 :=
    root_empty_score (fun l => RootMeasured.left (tables l)) (fun l => RootMeasured.right (tables l))
      (fun l (a : Id n) _ => Physical.amount a (tables l)) i k
  refine ⟨correct,distinct,fun _ => rfl,?_,?_,?_,fun _ => le_rfl⟩
  · intro k i
    exact iz k i
  · intro k
    change 2*k.val ∈ [2*k.val,2*k.val+1]
    simp
  · intro k hk i
    have hb := List.pairwise_cons.mp (correct.sorted k)
    have compare := (hb.1 (2*k.val+1) List.mem_cons_self).2 i
    exact iz k i ▸ compare

/-- The initial zero-benchmark call and a recursive call protected by
the signed ownership refinement both give an affordable whole to each
participant. -/
def Affordable (w : World n) (f : Call n) (a : Id n) : Prop :=
  ∃ k ∈ f.labels, (f.benchmark a).read w.d ≤ w.records.score a (f.margin k)

theorem root_affords (v : Profile n) (cutter : Id n) (tables : Id n → SuffixCut.Table n)
    (h : Configuration v tables ⟨0,RootMeasured.initial tables⟩ (rootRequest cutter)) (a : Id n) :
    Affordable ⟨0,RootMeasured.initial tables⟩ (rootRequest cutter) a := by
  have mem : cutter ∈ (rootRequest cutter).labels := by simp [rootRequest]
  exact ⟨cutter,mem,(h.positive cutter mem a).le⟩

theorem Changes.fixed_le {T : Id n → Id n → Prop} {w y} (c : Changes T w y)
    {q t : Quantity n} (knownQ : q.known w) (knownT : t.known w)
    (fixedQ : q.fixed T) (fixedT : t.fixed T) (h : q.read w ≤ t.read w) :
    q.read y ≤ t.read y :=
  h.lt_or_eq.elim (fun lt => (c.strict q t knownQ knownT lt).le)
    (fun eq => (c.frozen q t knownQ knownT fixedQ fixedT eq).le)

/-- While an entrant awaits her turn, marking and ownership updates by
previous participants preserve launch-time favorites and feasibility. -/
theorem launch_favorite (v : Profile n) (tables : Id n → SuffixCut.Table n) {w y : World n}
    {f : Call n} (cfg : Configuration v tables w f) {T : Id n → Id n → Prop}
    (progress : Changes T w y) (a : Id n) (off : ∀ k, ¬ T a k)
    (affordable : Affordable w f a) {k} (picked : favorite w a f.margin f.labels = some k) :
    k ∈ f.labels ∧
      (∀ l ∈ f.labels, y.records.score a (f.margin l) ≤ y.records.score a (f.margin k)) ∧
      (f.benchmark a).read y.d ≤ y.records.score a (f.margin k) := by
  obtain ⟨hk,pref⟩ := favorite_spec w a _ _ picked
  have favoriteNow (l : Id n) (hl : l ∈ f.labels) :
      y.records.score a (f.margin l) ≤ y.records.score a (f.margin k) :=
    progress.fixed_le (q:=.entry a l (f.margin l)) (t:=.entry a k (f.margin k))
      (cfg.marginNames l) (cfg.marginNames k) (off _) (off _) (pref l hl)
  obtain ⟨j,hj,b⟩ := affordable
  have can := progress.fixed_le (q:=.scalar (f.benchmark a)) (t:=.entry a j (f.margin j))
    (cfg.dims a) (cfg.marginNames j) trivial (off _) b
  exact ⟨hk,favoriteNow,can.trans (favoriteNow j hj)⟩

/-- The base of the recursion constructs the actual whole suffix it returns;
the geometric label and its stable record occur in the decision tree itself. -/
theorem singleton_return (depth : ℕ) (v : Profile n) (tables : Id n → SuffixCut.Table n)
    (w : World n) (f : Call n) (cfg : Configuration v tables w f) (a : Id n)
    (crew : f.agents = [a]) (affords : Affordable w f a) :
    ∃ k ∈ f.labels, run (depth+1) w f = Script.ok ⟨w,[⟨a,k,f.margin k⟩]⟩ ∧
      Good w f [⟨a,k,f.margin k⟩] := by
  cases pick : favorite w a f.margin f.labels with
  | none =>
    obtain ⟨l,hl,_⟩ := affords
    rw [(favorite_none _ _ _ _).mp pick] at hl
    cases hl
  | some k =>
    obtain ⟨mem,pref⟩ := favorite_spec _ _ _ _ pick
    obtain ⟨l,hl,enough⟩ := affords
    refine ⟨k,mem,?_,add_free (good_nil _ _) (by simp) rfl mem (cfg.marginNames _)
      (enough.trans (pref l hl)) pref⟩
    simp [run,crew,stages,stage,pick,occupied,Script.bind]

end AzizMackenzie.SubCoreMachine
