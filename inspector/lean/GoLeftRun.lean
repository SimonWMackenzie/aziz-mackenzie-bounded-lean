import GoLeftTables
namespace AzizMackenzie.GoLeftPhysical
open GoLeftControl Target Physical PhysicalTarget SuffixCut ExtractionMarks Set

variable {n : ℕ} {J : Type*} [DecidableEq J]

structure Ledger (J : Type*) (n : ℕ) where
  live : Finset J
  assigned : Allocation n
  unassigned : Table n

namespace Tables

def scraps (t : Tables J n) (o : Orders n) (d : Fin n → ℕ) (who : Equiv.Perm (Fin n))
    (feeRows : Finset J) (chosen : Option (Fin n)) (j : J) (k : Fin n) : Table n :=
  ((List.range (o.names k).length).filter fun g =>
    decide (position o k (who k) ≤ g ∧ ¬ (j ∈ feeRows ∧ chosen = some k ∧ g = d k))).flatMap
      (t.strip j k)

def payout {q : ℕ} (a : Allocation q) (rank : ℕ) : List Target.Cell :=
  if h : rank < q then a ⟨rank,h⟩ else []

/-- Freeze every discarded row exactly once. A shared strip is paid to its
recursive recipients. Other strips past the holder's own mark return to the residue. -/
noncomputable def freeze (t : Tables J n) (o : Orders n) (d : Fin n → ℕ)
    (who : Equiv.Perm (Fin n)) (old : Ledger J n) (keep removed feeRows : Finset J)
    (chosen : Option (Fin n)) (pay : Allocation n) : Ledger J n where
  live := keep
  assigned := fun i => (old.assigned i ++ removed.toList.flatMap (fun j =>
    asCells (t.holding j (who.symm i) (position o (who.symm i) i)))) ++ pay i
  unassigned := old.unassigned ++ removed.toList.flatMap fun j =>
    (List.finRange n).flatMap (t.scraps o d who feeRows chosen j)

theorem advanceBound (o : Orders n) {d : Fin n → ℕ} (bounds : ∀ i, d i ≤ (o.names i).length)
    (k : Fin n) (pending : d k < (o.names k).length) : ∀ i, advance d k i ≤ (o.names i).length := by
  intro i
  by_cases eq : i = k
  · simpa [advance,eq] using pending
  · simpa [advance,eq] using bounds i

def planCost (q b : ℕ) : ℕ → ℕ
  | 0 => b
  | steps+1 => q*2 + planCost q b steps

theorem planCost_eq (q b steps : ℕ) : planCost q b steps = steps*(q*2)+b := by
  induction steps with
  | zero => simp [planCost]
  | succ steps ih => rw [planCost,ih]; ring

/-- All choices here are functions of labelled saved pieces, their reported
values, and the query history. No valuation or measure is an argument. -/
noncomputable def runPlan (t : Tables J n) (o : Orders n) {b q : ℕ}
    (child : (m : ℕ) → 0 < m → m < n → Program m q)
    (next : Fin n → Ledger J n → Program n b)
    {holder : Equiv.Perm (Fin n)} {d : Fin n → ℕ} (plan : Plan o holder d) :
    (old : Ledger J n) → old.live.card = GoLeft.stock (unused d) →
    (∀ i, d i ≤ (o.names i).length) → Program n (planCost q b plan.steps) :=
  match plan with
  | @Plan.separate _ _ _ depths r k _ _ => fun old _ _ =>
    next k (t.freeze o depths r.after old ∅ old.live ∅ none (fun _ => []))
  | @Plan.attach _ _ _ depths r k eligible pending rest => fun old size bounds =>
    let policy := selectRound o depths k eligible.2 (bounds k) old.live size
      (t.leftWeight depths k) (t.newWeight depths k)
    let group := previouslyHeld o k (depths k) (bounds k)
    let smaller : depths k+1 < n := by have := eligible.2; omega
    dividePool group policy.secondSet (fun j => t.strip j k (depths k)) (fun al =>
      let state := t.freeze o depths r.after old policy.stageTwo.keep
        (policy.firstSet ∪ policy.secondSet) policy.secondSet (some k)
        (fun i => payout al (position o k i))
      t.runPlan o child next rest state (selectRound_stock o depths k eligible.2
        (bounds k) old.live size (t.leftWeight depths k) (t.newWeight depths k))
        (advanceBound o bounds k (pending k eligible))) (child _ (Nat.zero_lt_succ _) smaller)

end Tables
end AzizMackenzie.GoLeftPhysical



