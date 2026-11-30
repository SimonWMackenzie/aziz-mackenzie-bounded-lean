import SubCorePrices

namespace AzizMackenzie.SubCoreMachine
open Records
variable {n : ℕ}

/-- The last nested call filled the contested labels. The actual sole
outsider takes its favorite uncontested whole piece. -/
theorem finish_good {w : World n} {f child : Call n} {ys : List (Hand n)}
    (good : Good w child ys) (players free : List (Id n)) (initial : List (Hand n))
    (cash : Id n → Scalar) (prices : Prices w f players free cash initial)
    (candidate : ∀ h ∈ ys, h.agent ∈ players)
    (paid : ∀ h ∈ ys, (cash h.agent).read w.d ≤ w.records.score h.agent h.record)
    (inParent : ∀ l ∈ child.labels, l ∈ f.labels)
    (between : ∀ l ∈ child.labels, ∀ j, w.records.score j (child.margin l) ≤ w.records.score j (f.margin l))
    (elsewhere : ∀ l ∈ free, l ∈ f.labels ∧ l ∉ child.labels)
    (partition : ∀ l ∈ f.labels, l ∈ child.labels ∨ l ∈ free)
    (filled : ∀ l ∈ child.labels, occupied ys l = true)
    (named : ∀ k, f.margin k ∈ w.records.chain k) {a k : Id n} (new : a ∉ ys.map Hand.agent)
    (active : a ∈ players) (outsider : hasAgent initial a = false)
    (pick : favorite w a f.margin free = some k)
    (cap : ∀ l ∈ child.labels, w.records.score a (child.margin l) ≤ (cash a).read w.d) :
    Good w f (⟨a,k,f.margin k⟩::ys) := by
  obtain ⟨mem,pref⟩ := favorite_spec _ _ _ _ pick
  obtain ⟨allow,unused⟩ := elsewhere k mem
  have exactValue := prices.selected active outsider pick
  have vacant : k ∉ ys.map Hand.label := by
    rintro h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    exact unused (eq ▸ good.allowed q hq)
  constructor
  · exact List.nodup_cons.mpr ⟨new,good.agents⟩
  · exact List.nodup_cons.mpr ⟨vacant,good.labels⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact allow
    · exact inParent _ (good.allowed x h)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact named _
    · exact good.named x h
  · intro x hx j
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_rfl
    · exact (good.inside x h j).trans (between _ (good.allowed x h) j)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact (prices.above a active).trans_eq exactValue.symm
    · exact (prices.above _ (candidate x h)).trans (paid x h)
  · intro x hx t ht
    rcases List.mem_cons.mp hx with rfl | h
    · rcases List.mem_cons.mp ht with rfl | tmem
      · exact le_rfl
      · exact (good.inside t tmem _).trans ((cap _ (good.allowed t tmem)).trans_eq exactValue.symm)
    · rcases List.mem_cons.mp ht with rfl | tmem
      · exact (prices.dominates _ (candidate x h) _ mem).trans (paid x h)
      · exact good.envy x h t tmem
  · intro x hx l hl missing
    have wasFree : occupied ys l = false := (Bool.or_eq_false_iff.mp missing).2
    have outside : l ∈ free := (partition l hl).resolve_left fun within =>
      Bool.noConfusion (wasFree.symm.trans (filled _ within))
    rcases List.mem_cons.mp hx with rfl | h
    · exact pref _ outside
    · exact (prices.dominates _ (candidate x h) l outside).trans (paid x h)

end AzizMackenzie.SubCoreMachine
