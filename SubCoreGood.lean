import SubCoreMachine

namespace AzizMackenzie.SubCoreMachine

open Records
variable {n : ℕ}

/-- The common margin is a named record. The weak comparison for every
observer expresses containment on that label, including coincident physical
endpoints which have distinct symbolic positions. -/
structure Good (w : World n) (f : Call n) (xs : List (Hand n)) : Prop where
  agents : (xs.map Hand.agent).Nodup
  labels : (xs.map Hand.label).Nodup
  allowed : ∀ h ∈ xs, h.label ∈ f.labels
  named : ∀ h ∈ xs, h.record ∈ w.records.chain h.label
  inside : ∀ h ∈ xs, ∀ j, w.records.score j h.record ≤ w.records.score j (f.margin h.label)
  meets : ∀ h ∈ xs, (f.benchmark h.agent).read w.d ≤ w.records.score h.agent h.record
  envy : ∀ h ∈ xs, ∀ q ∈ xs, w.records.score h.agent q.record ≤ w.records.score h.agent h.record
  free : ∀ h ∈ xs, ∀ k ∈ f.labels, occupied xs k = false →
      w.records.score h.agent (f.margin k) ≤ w.records.score h.agent h.record

theorem good_nil (w : World n) (f : Call n) : Good w f [] := by
  constructor <;> simp

theorem favorite_none (w : World n) (i : Id n) (m : Id n → ℕ) (ls : List (Id n)) :
    favorite w i m ls = none ↔ ls = [] := by
  cases ls with
  | nil => simp [favorite]
  | cons k ks =>
    cases h : favorite w i m ks with
    | none => simp [favorite,h]
    | some l =>
      by_cases better : w.records.score i (m k) < w.records.score i (m l) <;> simp [favorite,h,better]

theorem favorite_spec (w : World n) (i : Id n) (m : Id n → ℕ) (ls : List (Id n)) {k}
    (h : favorite w i m ls = some k) :
    k ∈ ls ∧ ∀ l ∈ ls, w.records.score i (m l) ≤ w.records.score i (m k) := by
  induction ls generalizing k with
  | nil => cases h
  | cons a ls ih =>
    cases e : favorite w i m ls with
    | none =>
      obtain rfl := (favorite_none w i m ls).mp e
      simp [favorite] at h
      subst k
      simp
    | some t =>
      obtain ⟨ht,hm⟩ := ih e
      by_cases bigger : w.records.score i (m a) < w.records.score i (m t)
      · have eq : t = k := by simpa [favorite,e,bigger] using h
        subst k
        exact ⟨List.mem_cons_of_mem _ ht,fun l hl => (List.mem_cons.mp hl).elim
          (fun eq => eq ▸ bigger.le) (hm l)⟩
      · have eq : a = k := by simpa [favorite,e,bigger] using h
        subst k
        refine ⟨List.mem_cons_self, fun l hl => ?_⟩
        rcases List.mem_cons.mp hl with rfl | inside
        · exact le_rfl
        · exact (hm _ inside).trans (le_of_not_gt bigger)

theorem add_free {w : World n} {f : Call n} {xs : List (Hand n)} (old : Good w f xs)
    {a k : Id n} (newAgent : a ∉ xs.map Hand.agent)
    (fresh : occupied xs k = false) (chosen : k ∈ f.labels)
    (named : f.margin k ∈ w.records.chain k)
    (enough : (f.benchmark a).read w.d ≤ w.records.score a (f.margin k))
    (pref : ∀ l ∈ f.labels, w.records.score a (f.margin l) ≤ w.records.score a (f.margin k)) :
    Good w f (⟨a,k,f.margin k⟩::xs) := by
  have nonmem : k ∉ xs.map Hand.label := by simpa [occupied,List.mem_map] using fresh
  constructor
  · exact List.nodup_cons.mpr ⟨newAgent,old.agents⟩
  · exact List.nodup_cons.mpr ⟨nonmem,old.labels⟩
  · intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact chosen
    · exact old.allowed h hh
  · intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact named
    · exact old.named h hh
  · intro h hh j
    rcases List.mem_cons.mp hh with rfl | hh
    · exact le_rfl
    · exact old.inside h hh j
  · intro h hh
    rcases List.mem_cons.mp hh with rfl | hh
    · exact enough
    · exact old.meets h hh
  · intro h hh q hq
    rcases List.mem_cons.mp hh with rfl | hh
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact (old.inside q hq a).trans (pref _ (old.allowed q hq))
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact old.free h hh k chosen fresh
      · exact old.envy h hh q hq
  · intro h hh l hl free
    rcases List.mem_cons.mp hh with rfl | hh
    · exact pref l hl
    · exact old.free h hh l hl (by simpa [occupied] using (Bool.or_eq_false_iff.mp free).2)

end AzizMackenzie.SubCoreMachine
