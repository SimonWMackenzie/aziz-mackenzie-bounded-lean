import GoLeftRanks
import GoLeftChoose

namespace AzizMackenzie.GoLeftControl
open GoLeftPhysical
variable {n : ℕ}

def unused (d : Fin n → ℕ) : Finset (GoLeft.Attachment n) :=
  Finset.univ.filter fun a => d a.1 ≤ a.2.val

theorem unused_zero : unused (fun _ : Fin n => 0) = Finset.univ := by
  ext a
  simp [unused]

def nextPair (d : Fin n → ℕ) (k : Fin n) (unfinished : d k < n-1) : GoLeft.Attachment n :=
  (k,⟨d k,unfinished⟩)

theorem pair_available (d : Fin n → ℕ) (k : Fin n) (live : d k < n-1) :
    nextPair d k live ∈ unused d := by simp [nextPair,unused]

theorem unused_advance (d : Fin n → ℕ) (k : Fin n) (live : d k < n-1) :
    unused (advance d k) = (unused d).erase (nextPair d k live) := by
  ext a
  obtain ⟨j,t⟩ := a
  by_cases eq : j = k
  · subst j
    simp [unused,advance,nextPair,Fin.ext_iff]
    omega
  · simp [unused,advance,nextPair,eq]

noncomputable def outsiders (o : Orders n) (k : Fin n) (d : ℕ) : List (Fin n) :=
  (Finset.univ \ (participants o k d).toFinset).sort (· ≤ ·)

theorem participants_unique (o : Orders n) (k : Fin n) (d : ℕ) :
    (participants o k d).Nodup := (word_unique o k).sublist (List.take_sublist ..)

theorem outsiders_unique (o : Orders n) (k : Fin n) (d : ℕ) :
    (outsiders o k d).Nodup := by simp [outsiders]

theorem outsiders_size (o : Orders n) (k : Fin n) (d : ℕ) (b : d ≤ (o.names k).length) :
    (outsiders o k d).length = n-(d+1) := by
  simp [outsiders,Finset.card_sdiff_of_subset, List.toFinset_card_of_nodup (participants_unique o k d),
    participants_size o k d b]

theorem outsiders_mem (o : Orders n) (k i : Fin n) (d : ℕ) (b : d ≤ (o.names k).length) :
    i ∈ outsiders o k d ↔ d < position o k i := by
  simp [outsiders,participants_mem o k i d b]

def previouslyHeld (o : Orders n) (k : Fin n) (g : ℕ) (b : g ≤ (o.names k).length)
    (rank : Fin (g+1)) : Fin n :=
  (word o k)[rank.val]'(by have := rank.isLt; simp [word]; omega)

theorem previouslyHeld_rank (o : Orders n) (k : Fin n) (g : ℕ) (b : g ≤ (o.names k).length)
    (i : Fin n) (h : position o k i < g+1) :
    previouslyHeld o k g b ⟨position o k i,h⟩ = i :=
  List.getElem_idxOf (h.trans_le (show g+1 ≤ (word o k).length by simp [word]; omega))

theorem member_injective (o : Orders n) (k : Fin n) (g : ℕ) (b : g ≤ (o.names k).length) :
    Function.Injective (previouslyHeld o k g b) := by
  intro a c eq
  have lookup (t : Fin (g+1)) : position o k (previouslyHeld o k g b t) = t.val :=
    (word_unique o k).idxOf_getElem t.val (by have := t.isLt; simp [word]; omega)
  have idx := congrArg (position o k) eq
  rw [lookup,lookup] at idx
  exact Fin.ext idx

variable {J : Type*} [DecidableEq J]

noncomputable def selectRound (o : Orders n) (d : Fin n → ℕ) (k : Fin n)
    (unfinished : d k < n-1) (bound : d k ≤ (o.names k).length)
    (pool : Finset J) (size : pool.card = GoLeft.stock (unused d)) (w v : Fin n → J → ℝ) :
    RoundPlan pool (outsiders o k (d k)) (participants o k (d k)) w v n (d k+1) :=
  planQuotas (pair_available d k unfinished) pool size _ _ w v
    (outsiders_unique o k (d k)) (participants_unique o k (d k))
    (outsiders_size o k (d k) bound) (participants_size o k (d k) bound)

theorem selectRound_stock (o : Orders n) (d : Fin n → ℕ) (k : Fin n)
    (unfinished : d k < n-1) (bound : d k ≤ (o.names k).length)
    (pool : Finset J) (size : pool.card = GoLeft.stock (unused d)) (w v : Fin n → J → ℝ) :
    (selectRound o d k unfinished bound pool size w v).stageTwo.keep.card =
      GoLeft.stock (unused (advance d k)) := by
  rw [unused_advance d k unfinished]
  exact survivor_stock (pair_available d k unfinished) size _

end AzizMackenzie.GoLeftControl

