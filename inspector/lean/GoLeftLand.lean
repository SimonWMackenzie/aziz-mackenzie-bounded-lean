import GoLeftMove

namespace AzizMackenzie.GoLeftPhysical
open Set MeasureTheory
variable {J A X : Type*} [DecidableEq J] [DecidableEq A] [Fintype A] [MeasurableSpace X]
variable (s : Snapshots J A X)

def land (j : J) (k : A) := s.held j k (s.extractors k).length
def rowLand (j : J) := ⋃ k, land s j k

def SeparatedRows : Prop :=
  ∀ j k j' k', (j,k) ≠ (j',k') → Disjoint (land s j k) (land s j' k')

def BankOutside (x : Holdings J A X) : Prop :=
  ∀ i j, j ∈ x.live → Disjoint (x.bank i) (rowLand s j)

theorem released_within (j : J) (k : A) {g : ℕ} (b : g ≤ (s.extractors k).length) :
    s.held j k g ⊆ land s j k := by
  rintro z (hz|hz)
  · exact Or.inl hz
  · exact Or.inr (prefix_mono _ b hz)

theorem strip_within (j : J) (k : A) {g : ℕ} (b : g < (s.extractors k).length) :
    s.strip j k g ⊆ land s j k := fun z hz => Or.inr ((mem_prefix ..).mpr ⟨g,b,hz⟩)

theorem land_in_row (j : J) (k : A) : land s j k ⊆ rowLand s j := subset_iUnion _ k

theorem row_separation (separate : SeparatedRows s) (j t : J) (ne : j ≠ t) :
    Disjoint (rowLand s j) (rowLand s t) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨k,hk⟩ := mem_iUnion.mp a
  obtain ⟨l,hl⟩ := mem_iUnion.mp b
  exact (separate j k t l (fun eq => ne (congrArg Prod.fst eq))).notMem_of_mem_left hk hl

theorem held_disjoint_next (j : J) (k : A) {p g : ℕ} (le : p ≤ g) :
    Disjoint (s.held j k p) (s.strip j k g) := by
  apply disjoint_left.mpr
  rintro z (hz|hz) hs
  · exact (s.before_extraction j k g).notMem_of_mem_left hz hs
  · exact (prefix_disjoint_next (s.strips_disjoint j k) g).notMem_of_mem_left
      (prefix_mono _ le hz) hs

theorem award_strip_separate (separate : SeparatedRows s) (j : J) (k : A) (d : A → ℕ)
    (released : ∀ l, d l ≤ (s.extractors l).length) (label : A ≃ A)
    (legal : ∀ i, s.rank (label i) i ≤ d (label i)) (i : A)
    (fresh : d k < (s.extractors k).length) : Disjoint (award s label i j) (s.strip j k (d k)) := by
  by_cases eq : label i = k
  · change Disjoint (s.held j (label i) (s.rank (label i) i)) _
    have bound := legal i
    rw [eq] at bound ⊢
    exact held_disjoint_next s _ _ bound
  · apply (separate j (label i) j k (fun e => eq (congrArg Prod.snd e))).mono
    · exact released_within s j (label i) ((legal i).trans (released _))
    · exact strip_within s j k fresh

theorem cash_separate (separate : SeparatedRows s) (x : Holdings J A X) (out : BankOutside s x)
    (k : A) (bound : ∀ l, x.depth l ≤ (s.extractors l).length)
    (fresh : x.depth k < (s.extractors k).length) (label : A ≃ A)
    (legal : ∀ i, s.rank (label i) i ≤ x.depth (label i))
    (removed shareRows : Finset J) (inLive : removed ⊆ x.live) (inRows : shareRows ⊆ removed)
    {q : ℕ} (share : Fin q → Set X)
    (split : Main.Division (pool shareRows (fun j => s.strip j k (x.depth k))) share) (i : A) :
    Deposit removed (x.bank i) (award s label i) (paidSet share (s.rank k i)) := by
  apply deposit_of_rows removed shareRows inRows (x.bank i) (rowLand s)
    (award s label i) (fun j => s.strip j k (x.depth k)) _ _ _ _ _ _ share split
  · exact fun _ _ _ _ neq => row_separation s separate _ _ neq
  · exact fun j hj => out i j (inLive hj)
  · exact fun j _ => (released_within s j _ ((legal i).trans (bound _))).trans (land_in_row s j _)
  · exact fun j _ => (strip_within s j k fresh).trans (land_in_row s j k)
  · exact fun j _ => award_strip_separate s separate j k x.depth bound label legal i fresh
  · exact fun j _ => (s.base_meas j _).union (prefix_measurable (s.strip_meas j _) _)

theorem shared_separate (separate : SeparatedRows s) (rows : Finset J) (k : A) {g : ℕ}
    (b : g < (s.extractors k).length) :
    (rows : Set J).PairwiseDisjoint (fun j => s.strip j k g) := by
  intro j _ t _ ne
  exact (row_separation s separate j t ne).mono
    ((strip_within s j k b).trans (land_in_row s j k))
    ((strip_within s t k b).trans (land_in_row s t k))

end AzizMackenzie.GoLeftPhysical

