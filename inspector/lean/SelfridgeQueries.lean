import SelfridgeBlocks

/-! Robertson--Webb queries for the three-agent Selfridge--Conway protocol.
The coordinates attached to a block specify endpoint ownership. This avoids
discarding a single point when the input has zero-value intervals. -/
namespace AzizMackenzie.Selfridge
open AzizMackenzie.Target MeasureTheory

structure Three (α : Type*) where
  first : α
  second : α
  third : α

namespace Three
def map {α β : Type*} (f : α → β) (p : Three α) : Three β :=
  ⟨f p.first, f p.second, f p.third⟩
end Three

inductive OrderThree
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq

def OrderThree.apply {α : Type*} (o : OrderThree) (p : Three α) : Three α :=
  match o with
  | .abc => p
  | .acb => ⟨p.first, p.third, p.second⟩
  | .bac => ⟨p.second, p.first, p.third⟩
  | .bca => ⟨p.second, p.third, p.first⟩
  | .cab => ⟨p.third, p.first, p.second⟩
  | .cba => ⟨p.third, p.second, p.first⟩

noncomputable def descending (p : Three ℝ) : OrderThree :=
  if p.second ≤ p.first then
    if p.third ≤ p.second then .abc
    else if p.third ≤ p.first then .acb else .cab
  else if p.third ≤ p.first then .bac
    else if p.third ≤ p.second then .bca else .cba

theorem descending_sorted (p : Three ℝ) :
    let q := (descending p).apply p
    q.third ≤ q.second ∧ q.second ≤ q.first := by
  dsimp only
  unfold descending
  split_ifs <;> simp only [OrderThree.apply] <;> constructor <;> linarith

theorem apply_map {α β : Type*} (o : OrderThree) (f : α → β) (p : Three α) :
    o.apply (p.map f) = (o.apply p).map f := by cases o <;> rfl

def Legal3 (p : Three Block) : Prop := p.first.Legal ∧ p.second.Legal ∧ p.third.Legal

theorem legal_order (o : OrderThree) (p : Three Block) (hp : Legal3 p) :
    Legal3 (o.apply p) := by
  obtain ⟨ha,hb,hc⟩ := hp
  cases o <;> exact ⟨by assumption, by assumption, by assumption⟩

theorem equal_order {α β : Type*} (o : OrderThree) (p : Three α) (f : α → β) (t : β)
    (hx : f p.first = t) (hy : f p.second = t) (hz : f p.third = t) :
    f (o.apply p).first = t ∧ f (o.apply p).second = t ∧ f (o.apply p).third = t := by
  cases o <;> exact ⟨by assumption, by assumption, by assumption⟩

def readThree {n k} (i : Fin n) (p : Three Block) (next : Three ℝ → Program n k) :
    Program n (k+3) :=
  .eval i p.first.a p.first.b fun x =>
  .eval i p.second.a p.second.b fun y =>
  .eval i p.third.a p.third.b fun z => next ⟨x,y,z⟩

theorem readThree_ok {n k} (v : Profile n) (i : Fin n) (p : Three Block)
    (next : Three ℝ → Program n k) (h : Legal3 p)
    (hn : Verified v (next (p.map (fun b => b.mass (v.μ i))))) :
    Verified v (readThree i p next) := by
  letI := v.atomless i
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  simpa [Three.map, Block.mass_eq_value] using hn

/-- Split at two consecutive third-value cuts. The bounded primitive accepts
all Cut replies and clips at the input block's endpoint on a plateau. -/
noncomputable def thirds {n k} (i : Fin n) (p : Block) (next : Three Block → Program n k) :
    Program n (k+3) :=
  .eval i p.a p.b fun total =>
  boundedCut i p (total/3) fun x =>
  boundedCut i (p.right x) (total/3) fun y =>
  next ⟨p.left x, (p.right x).left y, (p.right x).right y⟩

/-- In addition to equal values, the continuation receives the two physical
cuts witnessing the partition, including for identically zero valuations. -/
theorem thirds_ok {n k} (v : Profile n) (i : Fin n) (p : Block)
    (next : Three Block → Program n k) (hp : p.Legal)
    (hn : ∀ x y, p.a ≤ x → x ≤ y → y ≤ p.b →
      (p.left x).mass (v.μ i) = p.mass (v.μ i)/3 →
      ((p.right x).left y).mass (v.μ i) = p.mass (v.μ i)/3 →
      ((p.right x).right y).mass (v.μ i) = p.mass (v.μ i)/3 →
      Verified v (next ⟨p.left x, (p.right x).left y, (p.right x).right y⟩)) :
    Verified v (thirds i p next) := by
  letI := v.finite i
  letI := v.atomless i
  refine ⟨hp, ?_⟩
  have nonneg : 0 ≤ p.mass (v.μ i) := measureReal_nonneg
  change Verified v (boundedCut i p (value (v.μ i) p.a p.b / 3) _)
  rw [← p.mass_eq_value (v.μ i)]
  apply boundedCut_ok v i p _ _ hp (by linarith) (by linarith)
  intro x hax hxb hx
  have hrem := p.sum_mass (v.μ i) x hax hxb
  apply boundedCut_ok v i (p.right x) _ _ hxb (by linarith) (by linarith)
  intro y hxy hyb hy
  have hlast := (p.right x).sum_mass (v.μ i) y hxy hyb
  apply hn x y hax hxy hyb hx hy
  linarith

end AzizMackenzie.Selfridge

