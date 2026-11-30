import MainTests

/-! Count successful gap selections by the fixed snapshot, target and
observer. A statistical log is a proof object and is never queried by Main. -/
namespace AzizMackenzie.MainSchedule
open Target Physical ExtractionMarks MeasuredExits
abbrev Token (N n : ℕ) := Fin N × ((k : Fin n) × {i : Fin n // i ∈ (Finset.univ.erase k)})
abbrev tokenCount (N n : ℕ) := Fintype.card (Token N n)
def raw {N n} (t : Token N n) : Key N n := (t.1,t.2.1,t.2.2.val)
noncomputable def label {N n} (i : Fin (tokenCount N n)) : Key N n :=
  raw ((Fintype.equivFin (Token N n)).symm i)
noncomputable def code {N n} (t : Key N n) (distinct : t.2.1 ≠ t.2.2) : Fin (tokenCount N n) :=
  Fintype.equivFin (Token N n) (t.1,⟨t.2.1,⟨t.2.2,Finset.mem_erase.mpr ⟨Ne.symm distinct,Finset.mem_univ _⟩⟩⟩)

theorem label_code {N n} (t : Key N n) (ne : t.2.1≠t.2.2) : label (code t ne) = t := by
  unfold label code
  rw [Equiv.symm_apply_apply]
  rfl

theorem number_labels (N n : ℕ) : tokenCount N n = N*n*(n-1) := by
  simp [tokenCount,Token,Fintype.card_sigma,Nat.mul_assoc]

structure Journal {N n} (base : Bases N n) (q : ℝ) (B k : ℕ) (current : Table n) where
  choose : ℕ → Fin (tokenCount N n)
  mass : ℕ → Fin (tokenCount N n) → ℝ
  now : ∀ h, mass k h = amount (label h).2.2 current
  nonneg : ∀ t<k, ∀ h, 0 ≤ mass t h
  decreasing : ∀ t<k, ∀ h, mass (t+1) h ≤ mass t h
  contracts : ∀ t<k, mass (t+1) (choose t) ≤ q*mass t (choose t)
  between : ∀ t<k, (q^B)^2 * mass t (choose t) < bonus base (label (choose t)) ∧
    bonus base (label (choose t)) < Real.sqrt (q^B) * mass t (choose t)

theorem Journal.length_bound {N n q B k current} {base : Bases N n}
    (log : Journal base q B k current) (hB : 0<B) (hq : 0<q) (h1 : q≤1) :
    k ≤ tokenCount N n*(2*B) :=
  (GapCount.gap_selections hB hq h1 log.choose log.mass (fun h => bonus base (label h))
    log.nonneg log.decreasing log.contracts log.between).2

noncomputable def Journal.empty {N n} (base : Bases N n) (seed : Fin (tokenCount N n))
    (q : ℝ) (B : ℕ) (xs : Table n) : Journal base q B 0 xs where
  choose := fun _ => seed
  mass := fun _ h => amount (label h).2.2 xs
  now := fun _ => rfl
  nonneg := by omega
  decreasing := by omega
  contracts := by omega
  between := by omega

noncomputable def Journal.append {N n q B k} {xs ys : Table n} {base : Bases N n}
    (j : Journal base q B k xs) (i : Fin (tokenCount N n))
    (nn : ∀ h, 0≤amount h xs) (le : ∀ h, amount h ys ≤ amount h xs)
    (shrink : amount (label i).2.2 ys ≤ q*amount (label i).2.2 xs)
    (gap : (q^B)^2*amount (label i).2.2 xs < bonus base (label i) ∧
      bonus base (label i) < Real.sqrt (q^B)*amount (label i).2.2 xs) : Journal base q B (k+1) ys where
  choose := fun t => if t=k then i else j.choose t
  mass := fun t h => if t=k+1 then amount (label h).2.2 ys else j.mass t h
  now := by simp
  nonneg := by
    intro t ht a
    by_cases eq : t=k
    · subst t; simpa [j.now] using nn (label a).2.2
    · simpa only [if_neg (by omega : t≠k+1)] using j.nonneg t (by omega) a
  decreasing := by
    intro t ht a
    by_cases eq : t=k
    · subst t; simpa [j.now] using le (label a).2.2
    · simpa only [if_neg (by omega : t+1≠k+1), if_neg (by omega : t≠k+1)] using j.decreasing t (by omega) a
  contracts := by
    intro t ht
    by_cases eq : t=k
    · subst t; simpa [j.now] using shrink
    · simpa only [if_neg eq,if_neg (by omega : t+1≠k+1), if_neg (by omega : t≠k+1)] using j.contracts t (by omega)
  between := by
    intro t ht
    by_cases eq : t=k
    · subst t; simpa [j.now] using gap
    · simpa only [if_neg eq,if_neg (by omega : t≠k+1)] using j.between t (by omega)

end AzizMackenzie.MainSchedule

