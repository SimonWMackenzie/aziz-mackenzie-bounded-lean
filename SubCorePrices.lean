import SubCoreOutsider

namespace AzizMackenzie.SubCoreMachine
open Records
variable {n : ℕ}

/-- The original contest prices stay numeric copies throughout admissions.
Every free alternative is worth at most the price and every initial outsider
has an alternative attaining it. -/
structure Prices (w : World n) (f : Call n) (players free : List (Id n))
    (b : Id n → Scalar) (initial : List (Hand n)) : Prop where
  born : ∀ i, (b i).d ≤ w.d
  above : ∀ i ∈ players, (f.benchmark i).read w.d ≤ (b i).read w.d
  dominates : ∀ i ∈ players, ∀ k ∈ free, w.records.score i (f.margin k) ≤ (b i).read w.d
  attained : ∀ i ∈ players, hasAgent initial i = false →
    ∃ k ∈ free, w.records.score i (f.margin k) = (b i).read w.d

theorem Prices.grow {w y : World n} {f players free b initial T}
    (p : Prices w f players free b initial) (g : Changes T w y)
    (dims : ∀ i, (f.benchmark i).d ≤ w.d) (named : ∀ k, f.margin k ∈ w.records.chain k)
    (off : ∀ i ∈ players, ∀ k ∈ free, ¬T i k) : Prices y f players free b initial := by
  refine ⟨fun i => (p.born i).trans g.dimension,?_,?_,?_⟩
  · intro i hi
    exact g.fixed_le (q:=.scalar (f.benchmark i)) (t:=.scalar (b i)) (dims _) (p.born _) trivial trivial
      (p.above i hi)
  · intro i hi k hk
    exact g.fixed_le (q:=.entry i k (f.margin k)) (t:=.scalar (b i)) (named _) (p.born _)
      (off i hi k hk) trivial (p.dominates i hi k hk)
  · intro i hi out
    obtain ⟨k,hk,e⟩ := p.attained i hi out
    exact ⟨k,hk,g.frozen (.entry i k (f.margin k)) (.scalar (b i)) (named _) (p.born _) (off _ hi _ hk)
      trivial e⟩

theorem Prices.selected {w : World n} {f players free b initial} (p : Prices w f players free b initial)
    {i k} (hi : i ∈ players) (out : hasAgent initial i = false) (picked : favorite w i f.margin free = some k) :
    w.records.score i (f.margin k) = (b i).read w.d := by
  obtain ⟨member,pref⟩ := favorite_spec _ _ _ _ picked
  obtain ⟨l,hl,attained⟩ := p.attained i hi out
  exact le_antisymm (p.dominates i hi k member) (attained.symm.trans_le (pref _ hl))

theorem prices_at_launch (w : World n) (f : Call n) (players free : List (Id n)) (ne : free ≠ [])
    (first : List (Hand n))
    (afford : ∀ i ∈ players, hasAgent first i = false → ∀ k, favorite w i f.margin free = some k →
      (f.benchmark i).read w.d ≤ w.records.score i (f.margin k)) :
    Prices w f players free (fun i => ⟨w.d,stageTarget w f free i⟩) first := by
  have born (i : Id n) : (⟨w.d,stageTarget w f free i⟩ : Scalar).read w.d = stageTarget w f free i :=
    Scalar.read_birth _
  have fav (i : Id n) : ∃ k, favorite w i f.margin free = some k := by
    cases e : favorite w i f.margin free with
    | none => exact (ne ((favorite_none _ _ _ _).mp e)).elim
    | some k => exact ⟨k,rfl⟩
  refine ⟨fun _ => le_rfl,fun i _ => (stageTarget_ge w f free i).trans_eq (born _).symm,?_,?_⟩
  · intro i hi l hl
    obtain ⟨k,hk⟩ := fav i
    rw [born,stageTarget,hk]
    exact ((favorite_spec _ _ _ _ hk).2 l hl).trans (le_max_right _ _)
  · intro i hi out
    obtain ⟨k,hk⟩ := fav i
    refine ⟨k,(favorite_spec _ _ _ _ hk).1,?_⟩
    simp only [stageTarget,hk,max_eq_right (afford i hi out k hk)]
    exact (Scalar.read_birth ⟨w.d,w.records.score i (f.margin k)⟩).symm

end AzizMackenzie.SubCoreMachine

