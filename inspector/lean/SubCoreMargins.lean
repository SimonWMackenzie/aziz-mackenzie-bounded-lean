import SubCoreExpand

namespace AzizMackenzie.SubCoreMachine
open Records
variable {n : ℕ}

def cutoff (w : World n) (f : Call n) (log : Log n) (won : List (Hand n)) (k : Id n) : ℕ :=
  ((rightmost w log won k).map Hand.record).getD (f.margin k)

theorem cutoff_named {w : World n} {phys} (v : Valid w.records phys)
    {f log old} (r : Round w f old log) (win : List (Hand n)) (k : Id n) :
    cutoff w f log win k ∈ w.records.chain k ∧ ∀ a,
    w.records.score a (cutoff w f log win k) ≤ w.records.score a (f.margin k) := by
  unfold cutoff
  cases ans : rightmost w log win k with
  | none => exact ⟨r.base k,fun _ => le_rfl⟩
  | some h =>
    obtain ⟨_,name,_,⟨e,he,pair,stamp⟩,_⟩ := scan_facts v ans
    have info := (r.inLog e he _ stamp).2
    rw [pair] at info
    exact ⟨name,info⟩

theorem release_marks {w : World n} {phys} (v : Valid w.records phys) {f old log}
    (round : Round w f old log) (win larger : List (Hand n))
    (more : ∀ i, hasAgent win i = true → hasAgent larger i = true) (k i : Id n) :
    w.records.score i (cutoff w f log win k) ≤ w.records.score i (cutoff w f log larger k) := by
  cases big : rightmost w log larger k with
  | none =>
    simpa only [cutoff,big,Option.map_none,Option.getD_none] using (cutoff_named v round win k).2 i
  | some h =>
    obtain ⟨_,name,outsider,⟨e,he,pair,stamp⟩,_⟩ := scan_facts v big
    have outside : hasAgent win h.agent = false := by
      cases hs : hasAgent win h.agent with
      | false => rfl
      | true =>
        have clash := more _ hs
        simp [outsider] at clash
    have eligible : Eligible log win k h.record :=
      ⟨e,he,congrArg Prod.snd pair,stamp,by simpa [pair] using outside⟩
    have existsMark := scan_present.mpr ⟨h.record,name,eligible⟩
    cases small : rightmost w log win k with
    | none => rw [small] at existsMark; cases existsMark
    | some q =>
      simpa [cutoff,big,small] using (scan_facts v small).2.2.2.2 h.record name eligible i

theorem initial_inside {b : Book n} {phys margin last} (sound : Records.ContestBatch.Sound b margin last phys)
    (players labels : List (Id n)) (f : Call n) (same : ∀ k, f.margin k = margin k)
    (win : List (Hand n)) {h} (hh : h ∈ initialWinners (bookWorld b) b.log players labels) :
    ∀ a, b.state.score a h.record ≤ b.state.score a (cutoff (bookWorld b) f b.log win h.label) := by
  obtain ⟨_,_,_,_,inside,cap⟩ := initial_marks sound hh
  intro a
  unfold cutoff
  cases got : rightmost (bookWorld b) b.log win h.label with
  | none => simpa [same] using (inside a).le
  | some t =>
    obtain ⟨_,name,_,⟨e,he,pair,stamp⟩,_⟩ := scan_facts sound.valid got
    exact cap _ name ⟨e,he,congrArg Prod.snd pair,stamp,rfl⟩ a

end AzizMackenzie.SubCoreMachine
