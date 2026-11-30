import ExitBranches
import ExtractionFamilies

/-! State and Core interface of a Main call. Each state contains actual cell
lists, their recorded values to every parent agent, and the current residue.
The only operation supplied as an argument is a single measured Core call. -/
namespace AzizMackenzie.MainSchedule
open Set MeasureTheory Target Physical Main ResidueLift ExtractionMarks MeasuredExits
abbrev Table (n : ℕ) := MeasuredExits.Table n

structure Answer (n : ℕ) where
  assigned : Fin n → Table n
  remainder : Table n

structure Core (n cost : ℕ) where
  ask : {b : ℕ} → Fin n → Table n → (Answer n → Program n b) → Program n (b+cost)

structure Local {n} (v : Profile n) (i : Fin n) (xs : Table n) (out : Answer n) : Prop where
  share : ∀ j, Checked v (out.assigned j)
  rest : Checked v out.remainder
  partition : Division (⋃ j, area (out.assigned j)) (fun j => area (out.assigned j))
  cover : area xs = (⋃ j, area (out.assigned j)) ∪ area out.remainder
  disjoint : Disjoint (⋃ j, area (out.assigned j)) (area out.remainder)
  envy : ∀ a b, amount a (out.assigned b) ≤ amount a (out.assigned a)
  smaller : ∀ j, amount j out.remainder ≤ amount j xs
  shrinks : amount i out.remainder ≤ (1-2/(n:ℝ))*amount i xs
  full : ∃ j ≠ i, amount i (out.assigned i) = amount i xs / n ∧
    amount i (out.assigned j) = amount i xs / n

def Honest {n c} (v : Profile n) (core : Core n c) : Prop :=
  ∀ {b} i xs, Checked v xs → ∀ next : Answer n → Program n b,
    (∀ out, Local v i xs out → Verified v (next out)) → Verified v (core.ask i xs next)

structure State (n : ℕ) where
  cake : Allocation n
  cash : Fin n → Fin n → ℝ
  remaining : Table n

def start {n} (xs : Table n) : State n := ⟨fun _ => [],fun _ _ => 0,xs⟩

noncomputable def State.add {n} (s : State n) (a : Answer n) : State n :=
  ⟨join s.cake (tableHoldings a.assigned), fun i j => s.cash i j + amount i (a.assigned j),a.remainder⟩

def bank {n} (s : State n) := ⋃ i, holdings s.cake i

structure Good {n} (v : Profile n) (whole : Set ℝ) (s : State n) : Prop where
  rest : Checked v s.remaining
  division : Division (bank s) (holdings s.cake)
  apart : Disjoint (bank s) (area s.remaining)
  cover : bank s ∪ area s.remaining = whole
  fair : EnvyFree v.μ (holdings s.cake)
  cash : ∀ i j, s.cash i j = (v.μ i).real (holdings s.cake j)

theorem start_ok {n} (v : Profile n) (xs : Table n) (h : Checked v xs) :
    Good v (area xs) (start xs) := by
  have empty : bank (start (n:=n) xs) = ∅ := by simp [start,bank,holdings,piece]
  refine ⟨h,⟨fun _ => MeasurableSet.empty,?_,rfl⟩,?_,?_,?_,?_⟩
  · intro i j ne; exact empty_disjoint _
  · rw [empty]; exact empty_disjoint _
  · rw [empty,empty_union]; rfl
  · intro i j; exact le_rfl
  · intro i j; simp [start,holdings,piece]

theorem good_add {n} (v : Profile n) {W : Set ℝ} {s : State n} (state : Good v W s)
    {i : Fin n} {a : Answer n} (out : Local v i s.remaining a) : Good v W (s.add a) := by
  letI (j : Fin n) := v.finite j
  let block := ⋃ j, area (a.assigned j)
  have whereShare (j : Fin n) : holdings (tableHoldings a.assigned) j = area (a.assigned j) :=
    physical_region v _ (out.share j)
  have pieces : holdings (tableHoldings a.assigned) = fun j => area (a.assigned j) := funext whereShare
  have split : Disjoint (bank s) block := state.apart.mono_right
    (out.cover ▸ subset_union_left)
  have remain : Disjoint (bank s) (area a.remainder) := state.apart.mono_right
    (out.cover ▸ subset_union_right)
  have d : Division block (holdings (tableHoldings a.assigned)) := pieces ▸ out.partition
  have ef : EnvyFree v.μ (holdings (tableHoldings a.assigned)) := by
    intro i j
    change (v.μ i).real (piece (asCells (a.assigned j))) ≤ (v.μ i).real (piece (asCells (a.assigned i)))
    rw [← physical_value v i _ (out.share j),← physical_value v i _ (out.share i)]
    exact out.envy _ _
  obtain ⟨div,fair⟩ := join_fair v s.cake _ state.division d split state.fair ef
  have bankEq : bank (s.add a) = bank s ∪ block := div.covers
  refine ⟨out.rest,bankEq.symm ▸ div,?_,?_,fair,?_⟩
  · rw [bankEq]; exact disjoint_union_left.mpr ⟨remain,out.disjoint⟩
  · rw [bankEq,union_assoc]
    change bank s ∪ ((⋃ j, area (a.assigned j)) ∪ area a.remainder) = W
    rw [← out.cover,state.cover]
  · intro i j
    change s.cash i j + amount i (a.assigned j) = (v.μ i).real (holdings (join _ _) j)
    rw [holdings_join,combine_value v.μ state.division d split,state.cash,physical_value v i _ (out.share j)]
    rfl

end AzizMackenzie.MainSchedule

