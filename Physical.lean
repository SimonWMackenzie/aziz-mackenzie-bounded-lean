import IntervalLists
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! A Robertson–Webb primitive for cutting a residue represented by a list of
physical intervals. The input table contains the masses of the current
components. The search reads cached values, splitting at most one component.
Agents are indexed by `Fin n`; the answer to each recording evaluation occurs
in the transcript. -/

namespace AzizMackenzie.Physical

open AzizMackenzie.IntervalLists

abbrev UnitCake := Set.Icc (0 : ℝ) 1

/-- Cumulative-value representation of an additive divisible interval
valuation. The cumulative value may be constant on an interval or everywhere. -/
structure Valuation where
  cumulative : ℝ → ℝ
  monotone : MonotoneOn cumulative UnitCake
  continuous : ContinuousOn cumulative UnitCake

def Valuation.mass (v : Valuation) (a b : ℝ) := v.cumulative b - v.cumulative a

theorem Valuation.nonneg (v : Valuation) {a b : ℝ} (ha : a ∈ UnitCake)
    (hb : b ∈ UnitCake) (hab : a ≤ b) : 0 ≤ v.mass a b :=
  sub_nonneg.mpr (v.monotone ha hb hab)

theorem Valuation.prefix_exists (v : Valuation) {a b t : ℝ}
    (ha : a ∈ UnitCake) (hb : b ∈ UnitCake) (hab : a ≤ b)
    (ht : 0 ≤ t) (fit : t ≤ v.mass a b) :
    ∃ y ∈ Set.Icc a b, v.mass a y = t := by
  have hcont : ContinuousOn v.cumulative (Set.Icc a b) :=
    v.continuous.mono (fun _ hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
  have bounds : v.cumulative a + t ∈ Set.Icc (v.cumulative a) (v.cumulative b) := by
    unfold Valuation.mass at fit
    constructor <;> linarith
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hab hcont bounds
  exact ⟨y, hy, by unfold Valuation.mass; linarith⟩

structure Oracle (n : Nat) where
  cut : Fin n → ℝ → ℝ → ℝ
  evaluate : Fin n → ℝ → ℝ → ℝ

/-- A Cut may return any point at or after the starting endpoint that has
the requested mass. In particular an endpoint on a plateau is unrestricted. -/
structure Admissible {n : Nat} (V : Fin n → Valuation) (O : Oracle n) : Prop where
  evaluate : ∀ i a b, a ∈ UnitCake → b ∈ UnitCake → a ≤ b →
    O.evaluate i a b = (V i).mass a b
  cut : ∀ i a t, (∃ y ∈ Set.Icc a 1, (V i).mass a y = t) →
    O.cut i a t ∈ Set.Icc a 1 ∧ (V i).mass a (O.cut i a t) = t

/-- The oracle requirements are jointly satisfiable, including when an agent
has value zero everywhere. -/
theorem exists_admissible {n : Nat} (V : Fin n → Valuation) :
    ∃ O : Oracle n, Admissible V O := by
  classical
  let reply (i : Fin n) (a t : ℝ) :=
    if feasible : ∃ y ∈ Set.Icc a 1, (V i).mass a y = t then
      Classical.choose feasible
    else a
  refine ⟨⟨reply, fun i a b => (V i).mass a b⟩, fun _ _ _ _ _ _ => rfl, ?_⟩
  intro i a t feasible
  simpa only [reply, dif_pos feasible] using Classical.choose_spec feasible

/-- Every admissible reply to this strict-interior request is in its selected
component, even though the Cut is issued with no right-endpoint restriction. -/
theorem Admissible.interior {n : Nat} {V : Fin n → Valuation} {O : Oracle n}
    (ok : Admissible V O) (i : Fin n) {a b t : ℝ} (ha : a ∈ UnitCake)
    (hb : b ∈ UnitCake) (hab : a ≤ b) (ht : 0 < t) (fit : t < (V i).mass a b) :
    a < O.cut i a t ∧ O.cut i a t < b ∧ (V i).mass a (O.cut i a t) = t := by
  obtain ⟨y, hy, he⟩ := (V i).prefix_exists ha hb hab ht.le fit.le
  obtain ⟨hcut, hval⟩ := ok.cut i a t ⟨y, ⟨hy.1, hy.2.trans hb.2⟩, he⟩
  have hunit : O.cut i a t ∈ UnitCake := ⟨ha.1.trans hcut.1, hcut.2⟩
  refine ⟨lt_of_le_of_ne hcut.1 ?_, ?_, hval⟩
  · intro eqp
    rw [← eqp] at hval
    simp [Valuation.mass] at hval
    linarith
  · by_contra! h
    have mh := (V i).monotone hb hunit h
    unfold Valuation.mass at hval fit
    linarith

structure Cell (n : Nat) where
  ends : ℝ × ℝ
  cached : Fin n → ℝ

structure Cell.Valid {n : Nat} (V : Fin n → Valuation) (c : Cell n) : Prop where
  left : c.ends.1 ∈ UnitCake
  right : c.ends.2 ∈ UnitCake
  order : c.ends.1 ≤ c.ends.2
  values : ∀ j, c.cached j = (V j).mass c.ends.1 c.ends.2

def TableValid {n : Nat} (V : Fin n → Valuation) (xs : List (Cell n)) :=
  ∀ c ∈ xs, c.Valid V

def amount {n : Nat} (i : Fin n) : List (Cell n) → ℝ
  | [] => 0
  | c :: rest => c.cached i + amount i rest

inductive Reply (n : Nat)
  | cut (agent : Fin n) (start target result : ℝ)
  | eval (agent : Fin n) (start stop result : ℝ)

/-- Acquiring a fresh component table uses one evaluation per agent. -/
def readCell {n : Nat} (O : Oracle n) (a b : ℝ) : Cell n × List (Reply n) :=
  (⟨(a,b), fun j => O.evaluate j a b⟩,
    List.ofFn (fun j : Fin n => Reply.eval j a b (O.evaluate j a b)))

theorem readCell_correct {n : Nat} {V : Fin n → Valuation} {O : Oracle n}
    (ok : Admissible V O) {a b : ℝ} (ha : a ∈ UnitCake) (hb : b ∈ UnitCake)
    (hab : a ≤ b) :
    (readCell O a b).1.Valid V ∧ (readCell O a b).2.length = n :=
  ⟨⟨ha, hb, hab, fun j => ok.evaluate j a b ha hb hab⟩, by simp [readCell]⟩

/-- The total value of a union of ordered components can be recovered by
addition from their cache without further oracle access. -/
theorem amount_eq_integral {n : Nat} (V : Fin n → Valuation) (i : Fin n)
    (xs : List (Cell n)) (valid : TableValid V xs) :
    amount i xs = integral (V i).cumulative (xs.map Cell.ends) := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hc := (valid c (by simp)).values i
    have ht := ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons, amount, integral, hc, ht, Valuation.mass]

structure Result (n : Nat) where
  left : List (Cell n)
  right : List (Cell n)
  transcript : List (Reply n)

/-- Split off a prefix of requested total mass. No oracle is consulted to
decide which component to split. Exact boundaries use the existing endpoints. -/
noncomputable def split {n : Nat} (O : Oracle n) (i : Fin n) :
    List (Cell n) → ℝ → Result n
  | [], _ => ⟨[], [], []⟩
  | c :: cs, t =>
    if t ≤ 0 then ⟨[], c :: cs, []⟩
    else if c.cached i ≤ t then
      let r := split O i cs (t - c.cached i)
      ⟨c :: r.left, r.right, r.transcript⟩
    else
      let a := c.ends.1
      let b := c.ends.2
      let y := O.cut i a t
      let answers := fun j => O.evaluate j a y
      ⟨[⟨(a, y), answers⟩], ⟨(y, b), fun j => c.cached j - answers j⟩ :: cs,
       .cut i a t y :: List.ofFn (fun j : Fin n => Reply.eval j a y (answers j))⟩

structure Certified {n : Nat} (V : Fin n → Valuation) (i : Fin n)
    (xs : List (Cell n)) (t : ℝ) (r : Result n) : Prop where
  leftValid : TableValid V r.left
  rightValid : TableValid V r.right
  partition : Partition (xs.map Cell.ends) (r.left.map Cell.ends) (r.right.map Cell.ends)
  target : amount i r.left = t
  conserve : ∀ j, amount j r.left + amount j r.right = amount j xs
  cost : r.transcript.length ≤ n + 1

theorem split_certified {n : Nat} {V : Fin n → Valuation} {O : Oracle n}
    (ok : Admissible V O) (i : Fin n) (xs : List (Cell n)) (t : ℝ)
    (table : TableValid V xs) (nonnegative : 0 ≤ t) (fits : t ≤ amount i xs) :
    Certified V i xs t (split O i xs t) := by
  induction xs generalizing t with
  | nil =>
    have tz : t = 0 := le_antisymm fits nonnegative
    subst t
    exact ⟨table, table, .start [], rfl, fun _ => by simp [amount, split], by simp [split]⟩
  | cons c cs ih =>
    have hc := table c (by simp)
    have hcs : TableValid V cs := fun d hd => table d (List.mem_cons_of_mem _ hd)
    by_cases hz : t ≤ 0
    · have tz : t = 0 := le_antisymm hz nonnegative
      subst t
      simp only [split, le_refl, if_true]
      exact ⟨by simp [TableValid], table, .start _, rfl, fun _ => by simp [amount], by simp⟩
    · have ht : 0 < t := lt_of_not_ge hz
      by_cases hpass : c.cached i ≤ t
      · have remfit : t - c.cached i ≤ amount i cs := by
          change t ≤ c.cached i + amount i cs at fits
          linarith
        have cert := ih (t - c.cached i) hcs (sub_nonneg.mpr hpass) remfit
        simp only [split, hz, if_false, hpass, if_true]
        refine ⟨?_, cert.rightValid, .pass c.ends cert.partition, ?_, ?_, cert.cost⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact hc
          · exact cert.leftValid _ hd
        · simp only [amount, cert.target]
          ring
        · intro j
          simp only [amount]
          rw [add_assoc, cert.conserve]
      · have fit : t < (V i).mass c.ends.1 c.ends.2 := by
          rw [← hc.values]
          exact lt_of_not_ge hpass
        obtain ⟨hlt, hgt, target⟩ := ok.interior i hc.left hc.right hc.order ht fit
        let y := O.cut i c.ends.1 t
        have hy : y ∈ UnitCake := ⟨hc.left.1.trans hlt.le, hgt.le.trans hc.right.2⟩
        have ev (j : Fin n) : O.evaluate j c.ends.1 y = (V j).mass c.ends.1 y :=
          ok.evaluate j _ _ hc.left hy hlt.le
        let l : Cell n := ⟨(c.ends.1, y), fun j => O.evaluate j c.ends.1 y⟩
        let r : Cell n := ⟨(y, c.ends.2), fun j => c.cached j - O.evaluate j c.ends.1 y⟩
        have vl : l.Valid V := ⟨hc.left, hy, hlt.le, ev⟩
        have vr : r.Valid V := by
          refine ⟨hy, hc.right, hgt.le, ?_⟩
          intro j
          change c.cached j - O.evaluate j c.ends.1 y = (V j).mass y c.ends.2
          rw [hc.values, ev]
          unfold Valuation.mass
          ring
        simp only [split, hz, if_false, hpass]
        refine ⟨?_, ?_, .inside _ _ _ _ hlt.le hgt.le, ?_, ?_, by simp⟩
        · intro d hd
          change d ∈ [l] at hd
          simp only [List.mem_singleton] at hd
          exact hd ▸ vl
        · intro d hd
          change d ∈ r :: cs at hd
          rcases List.mem_cons.mp hd with rfl | hd
          · exact vr
          · exact hcs d hd
        · change O.evaluate i c.ends.1 y + 0 = t
          rw [ev, add_zero]
          exact target
        · intro j
          change O.evaluate j c.ends.1 y + 0 + (c.cached j - O.evaluate j c.ends.1 y +
            amount j cs) = c.cached j + amount j cs
          ring

theorem Certified.suffix_value {n : Nat} {V : Fin n → Valuation} {i : Fin n}
    {xs : List (Cell n)} {t : ℝ} {r : Result n} (h : Certified V i xs t r) :
    amount i r.right = amount i xs - t := by
  have conserve := h.conserve i
  rw [h.target] at conserve
  linarith

/-- Core/SubCore request a retained suffix of value b. Its complementary prefix
target is computed from the cache. This also covers b = 0 and b = total. -/
noncomputable def trim {n : Nat} (O : Oracle n) (i : Fin n) (xs : List (Cell n)) (b : ℝ) :=
  split O i xs (amount i xs - b)

theorem trim_certified {n : Nat} {V : Fin n → Valuation} {O : Oracle n}
    (ok : Admissible V O) (i : Fin n) (xs : List (Cell n)) (b : ℝ)
    (table : TableValid V xs) (zero : 0 ≤ b) (bound : b ≤ amount i xs) :
    Certified V i xs (amount i xs - b) (trim O i xs b) ∧
    amount i (trim O i xs b).right = b := by
  have cert := split_certified ok i xs (amount i xs - b) table (sub_nonneg.mpr bound)
    (sub_le_self _ zero)
  refine ⟨cert, ?_⟩
  rw [trim, cert.suffix_value]
  ring

end AzizMackenzie.Physical
