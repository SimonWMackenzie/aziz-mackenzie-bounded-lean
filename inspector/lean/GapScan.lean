import Mathlib.Order.Defs.LinearOrder

/-! A left-to-right search for two consecutive suffix records on opposite
sides of a trim target. This search uses comparisons of scores only. -/

namespace AzizMackenzie.GapScan

variable {T V : Type*} [LinearOrder V]

/-- Return the first adjacent transition to a score below the target,
together with the actual lists before and after these endpoints. -/
def locate (score : T → V) (t : V) (head : T) :
    List T → Option (List T × T × T × List T)
  | [] => none
  | x :: xs =>
    if score x < t then some ([], head, x, xs)
    else (locate score t x xs).map fun (pre, u, l, post) => (head :: pre, u, l, post)

/-- Starting above and ending below the target guarantees that the
returned neighboring records lie strictly on opposite sides when no
middle record has score exactly equal to the target. -/
theorem locate_success (score : T → V) (t : V) (head last : T) (middle : List T)
    (above : t < score head) (below : score last < t) (miss : ∀ r ∈ middle, score r ≠ t) :
    ∃ pre u l post, locate score t head (middle ++ [last]) = some (pre, u, l, post) ∧
      head :: (middle ++ [last]) = pre ++ u :: l :: post ∧ t < score u ∧ score l < t := by
  induction middle generalizing head with
  | nil =>
    exact ⟨[], head, last, [], by simp [locate, below], rfl, above, below⟩
  | cons x xs ih =>
    rcases lt_or_gt_of_ne (miss x (by simp)) with hx | hx
    · exact ⟨[], head, x, xs ++ [last], by simp [locate, hx], rfl, above, hx⟩
    · obtain ⟨pre, u, l, post, hloc, hlist, hu, hl⟩ :=
        ih x hx (fun r hr => miss r (List.mem_cons_of_mem _ hr))
      exact ⟨head :: pre, u, l, post, by simp [locate, not_lt_of_gt hx, hloc],
        congrArg (List.cons head) hlist, hu, hl⟩

/-- A successful scan always identifies an actual adjacency, without any
hypotheses on the input scores. -/
theorem locate_shape (score : T → V) (t : V) (head : T) (tail : List T)
    {pre : List T} {u l : T} {post : List T}
    (h : locate score t head tail = some (pre,u,l,post)) :
    head :: tail = pre ++ u :: l :: post := by
  induction tail generalizing head pre u l post with
  | nil => simp [locate] at h
  | cons x xs ih =>
    by_cases hx : score x < t
    · have he : (([] : List T),head,x,xs) = (pre,u,l,post) := by
        simpa [locate, hx] using h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      rfl
    · cases hr : locate score t x xs with
      | none => simp [locate, hx, hr] at h
      | some p =>
        obtain ⟨pp, uu, ll, ss⟩ := p
        have he : (head :: pp,uu,ll,ss) = (pre,u,l,post) := by
          simpa [locate, hx, hr] using h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact congrArg (List.cons head) (ih x hr)


end AzizMackenzie.GapScan

