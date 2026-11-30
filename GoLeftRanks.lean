import GoLeftGroup

namespace AzizMackenzie.GoLeftControl
variable {n : ℕ}

def word (o : Orders n) (k : Fin n) := k :: o.names k
def position (o : Orders n) (k i : Fin n) := (word o k).idxOf i

theorem word_unique (o : Orders n) (k : Fin n) : (word o k).Nodup :=
  List.nodup_cons.mpr ⟨o.no_owner k,o.unique k⟩

theorem position_eq (o : Orders n) (k i : Fin n) :
    position o k i = if i = k then 0 else (o.names k).idxOf i + 1 := by
  by_cases hi : i = k
  · subst i
    simp [position,word]
  · simp [position,word,hi,List.idxOf_cons_ne _ (Ne.symm hi)]

theorem offer_at (o : Orders n) (d : Fin n → ℕ) (k : Fin n) (h : d k ≤ (o.names k).length) :
    offer o d k = (word o k)[d k]'(by simp [word]; omega) := by
  have repr : offer o d k = ((word o k)[d k]?).getD k := by
    unfold offer
    cases e : d k <;> rfl
  rw [repr,List.getElem?_eq_getElem (by simp [word]; omega)]
  rfl

theorem position_offer (o : Orders n) (d : Fin n → ℕ) (k : Fin n)
    (b : d k ≤ (o.names k).length) : position o k (offer o d k) = d k := by
  rw [offer_at o d k b]
  exact (word_unique o k).idxOf_getElem (d k) (by simp [word]; omega)

theorem full_word (o : Orders n) (k : Fin n) (h : n-1 ≤ (o.names k).length) :
    ∀ i, i ∈ word o k := by
  have npos := k.isLt
  have wl : (word o k).length = n := by
    have b := o.shortLists k
    simp [word]
    omega
  have u : (word o k).toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [List.toFinset_card_of_nodup (word_unique o k),wl]
  intro i
  exact List.mem_toFinset.mp (u ▸ Finset.mem_univ i)

def Released (o : Orders n) (h : Equiv.Perm (Fin n)) (d : Fin n → ℕ) : Prop :=
  ∀ k, position o k (h k) ≤ d k

theorem initially_released (o : Orders n) : Released o (Equiv.refl _) (fun _ => 0) := by
  intro k
  simp [position,word]

theorem Round.released {o : Orders n} {h d} (r : Round o h d)
    (old : Released o h d) (bound : ∀ k, d k ≤ (o.names k).length) :
    Released o r.after d := by
  intro k
  by_cases on : h k ∈ r.cycle
  · by_cases live : d k < n-1
    · rw [Plan.new_holder r k ⟨on,live⟩,position_offer o d k (bound k)]
    · have full := le_of_not_gt live
      have mem := full_word o k (full.trans (bound k)) (r.after k)
      have lt := List.idxOf_lt_length_iff.mpr mem
      have small := o.shortLists k
      change (word o k).idxOf (r.after k) ≤ d k
      simp only [word,List.length_cons] at lt ⊢
      omega
  · have same : r.after k = h k := Graph.rotation_outside r.cycle r.nodup (h k) on
    rw [same]
    exact old k

theorem released_advance {o : Orders n} {h d} (old : Released o h d) (k : Fin n) :
    Released o h (advance d k) := by
  intro j
  by_cases e : j = k
  · simpa [advance,e] using (Nat.le_succ_of_le (old k))
  · simpa [advance,e] using old j

theorem Round.holder_of_position {o : Orders n} {h d} (r : Round o h d)
    (k : Fin n) (active : r.eligible k) (b : d k ≤ (o.names k).length)
    (i : Fin n) (atRank : position o k i = d k) : r.after.symm i = k := by
  apply r.after.injective
  rw [Equiv.apply_symm_apply,Plan.new_holder r k active,offer_at o d k b]
  have lt : position o k i < (word o k).length := by rw [atRank]; simp [word]; omega
  have e : i = (word o k)[position o k i] := (List.getElem_idxOf lt).symm
  calc
    i = (word o k)[position o k i] := e
    _ = (word o k)[d k] := by congr 1


def participants (o : Orders n) (k : Fin n) (d : ℕ) := (word o k).take (d+1)

theorem participants_size (o : Orders n) (k : Fin n) (d : ℕ) (bound : d ≤ (o.names k).length) :
    (participants o k d).length = d+1 :=
  List.length_take_of_le (by simp [word]; omega)

theorem participants_mem (o : Orders n) (k i : Fin n) (d : ℕ)
    (bound : d ≤ (o.names k).length) : i ∈ participants o k d ↔ position o k i ≤ d := by
  by_cases hm : i ∈ word o k
  · exact (List.mem_take_iff_idxOf_lt hm).trans Nat.lt_succ_iff
  · have no : i ∉ participants o k d := fun h => hm (List.mem_of_mem_take h)
    have hi := List.idxOf_eq_length_iff.mpr hm
    rw [iff_false_intro no]
    simp only [false_iff]
    change ¬ (word o k).idxOf i ≤ d
    rw [hi]
    simp only [word,List.length_cons]
    omega

end AzizMackenzie.GoLeftControl

