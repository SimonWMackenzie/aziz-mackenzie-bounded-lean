import GraphExchange
import Isomorphic

/-! The graph, exchanges, attachment labels, and final separating group depend
only on the order of the extractors on each family. The procedure below builds
that entire sequence before any physical discards are chosen. Each step is a
choice allowed by the printed cycle and separation instructions. -/
namespace AzizMackenzie.GoLeftControl
open Graph
open scoped BigOperators
variable {n : ℕ}
abbrev A (n : ℕ) := Fin n

structure Orders (n : ℕ) where
  names : A n → List (A n)
  no_owner : ∀ k, k ∉ names k
  unique : ∀ k, (names k).Nodup
  deficient : ∃ k, (names k).length < n - 1

def remaining (o : Orders n) (d : A n → ℕ) : ℕ := ∑ k, ((o.names k).length - d k)

def advance (d : A n → ℕ) (k : A n) : A n → ℕ :=
  fun j => if j = k then d j + 1 else d j

private theorem spend (o : Orders n) (d : A n → ℕ) (k : A n)
    (h : d k < (o.names k).length) :
    remaining o (advance d k) + 1 = remaining o d := by
  classical
  unfold remaining
  rw [← Finset.add_sum_erase (Finset.univ : Finset (A n)) _ (Finset.mem_univ k)]
  conv_rhs => rw [← Finset.add_sum_erase (Finset.univ : Finset (A n)) _ (Finset.mem_univ k)]
  have equal : ∑ i ∈ Finset.univ.erase k, ((o.names i).length - advance d k i) =
      ∑ i ∈ Finset.univ.erase k, ((o.names i).length - d i) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [advance, (Finset.mem_erase.mp hj).1]
  rw [equal]
  simp [advance]
  omega

/-- The owner is the initial offer. Attachment number b offers to the bth extractor. -/
def offer (o : Orders n) (d : A n → ℕ) (k : A n) : A n :=
  match d k with
  | 0 => k
  | t+1 => ((o.names k)[t]?).getD k

structure Round (o : Orders n) (holder : Equiv.Perm (A n)) (d : A n → ℕ) where
  cycle : Cycle (A n)
  nodup : cycle.Nodup
  edges : cycle.Chain (fun u v => points holder d (n-1) (offer o d) v u)
  hasLive : ∃ k, holder k ∈ cycle ∧ d k < n-1

def Round.eligible {o : Orders n} {h d} (r : Round o h d) (k : A n) : Prop :=
  h k ∈ r.cycle ∧ d k < n-1

noncomputable def Round.after {o : Orders n} {h d} (r : Round o h d) := h.trans (rotation r.cycle r.nodup)

private noncomputable def nextRound (o : Orders n) (h : Equiv.Perm (A n))
    (d : A n → ℕ) (bound : ∀ k, d k ≤ (o.names k).length) : Round o h d := by
  classical
  have live : ∃ k, d k < n-1 := o.deficient.imp (fun k hk => lt_of_le_of_lt (bound k) hk)
  let k := live.choose
  have ex := current_graph_cycle h d (n-1) (offer o d) k live.choose_spec
  let c := ex.choose
  refine ⟨c,ex.choose_spec.1,ex.choose_spec.2.1,?_⟩
  obtain ⟨u,hu,hunfinished⟩ := ex.choose_spec.2.2
  exact ⟨h.symm u,by simpa using hu,hunfinished⟩

inductive Plan (o : Orders n) : Equiv.Perm (A n) → (A n → ℕ) → Type
  | separate {h d} (r : Round o h d) (k : A n) (eligible : r.eligible k)
      (empty : d k = (o.names k).length) : Plan o h d
  | attach {h d} (r : Round o h d) (k : A n) (eligible : r.eligible k)
      (allPending : ∀ j, r.eligible j → d j < (o.names j).length)
      (rest : Plan o r.after (advance d k)) : Plan o h d

/-- The remaining-strip potential decreases by one at each attachment. -/
noncomputable def makePlan (o : Orders n) (h : Equiv.Perm (A n))
    (d : A n → ℕ) (bound : ∀ k, d k ≤ (o.names k).length) : Plan o h d := by
  classical
  let r := nextRound o h d bound
  by_cases stop : ∃ k, r.eligible k ∧ d k = (o.names k).length
  · exact .separate r stop.choose stop.choose_spec.1 stop.choose_spec.2
  · have pending (k : A n) (hk : r.eligible k) : d k < (o.names k).length :=
      lt_of_le_of_ne (bound k) (fun eq => stop ⟨k,hk,eq⟩)
    let k := r.hasLive.choose
    have eligible : r.eligible k := r.hasLive.choose_spec
    have next : ∀ j, advance d k j ≤ (o.names j).length := by
      intro j
      by_cases he : j = k
      · subst j
        simpa [advance] using pending k eligible
      · simpa [advance,he] using bound j
    exact .attach r k eligible pending (makePlan o r.after (advance d k) next)
termination_by remaining o d
decreasing_by
  exact (Nat.lt_succ_self _).trans_eq (spend o d k (pending k eligible))

noncomputable def Plan.exitLabel {o : Orders n} {h d} : Plan o h d → A n
  | .separate _ k _ _ => k
  | .attach _ _ _ _ rest => rest.exitLabel

theorem Plan.exitShort {o : Orders n} {h d} (p : Plan o h d) :
    (o.names p.exitLabel).length < n-1 := by
  induction p with
  | separate r k ok empty => exact empty ▸ ok.2
  | attach r k ok more rest ih => exact ih

noncomputable def Plan.steps {o : Orders n} {h d} : Plan o h d → ℕ
  | .separate .. => 0
  | .attach _ _ _ _ rest => rest.steps+1

theorem Plan.steps_le {o : Orders n} {h d} (p : Plan o h d) : p.steps ≤ remaining o d := by
  induction p with
  | separate => exact Nat.zero_le _
  | attach r k ok more rest ih =>
    exact (Nat.succ_le_succ ih).trans_eq (spend _ _ k (more k ok))

theorem Plan.new_holder {o : Orders n} {h d} (r : Round o h d) (k : A n)
    (ok : r.eligible k) : r.after k = offer o d k :=
  unfinished_exchange_holder h d (n-1) (offer o d) r.cycle r.nodup r.edges k ok.1 ok.2

end AzizMackenzie.GoLeftControl
