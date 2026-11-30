import FourFinishGraph
import FourScan
import FourSupport
import FourOrder

/-! The observable domination graph determines which of the three printed
endgames can be used. Role tuples are drawn from the same 24 permutations
as the correction procedure. -/
namespace AzizMackenzie.FourFinishChoice
open Finset
abbrev A := Fin 4

inductive Rule | pair | one | ordered
  deriving DecidableEq
abbrev Plan := FourScan.Tuple × Rule

def Allowed (D : A → A → Prop) (q : Plan) : Prop :=
  let p := FourScan.asFun q.1
  FourScan.distinct q.1 = true ∧ match q.2 with
    | .pair => D (p 0) (p 2) ∧ D (p 0) (p 3) ∧ D (p 1) (p 2) ∧ D (p 1) (p 3)
    | .one => D (p 0) (p 3) ∧ D (p 1) (p 3) ∧ D (p 2) (p 3)
    | .ordered => D (p 1) (p 0) ∧ D (p 2) (p 0) ∧ D (p 2) (p 1)

def plans := FourScan.perms.flatMap (fun p => [(p,Rule.pair),(p,.one),(p,.ordered)])

noncomputable def choose (D : A → A → Prop) : Plan := by
  classical
  exact (plans.find? (fun p => decide (Allowed D p))).getD (FourScan.asTuple id,Rule.ordered)

theorem choose_ok (D : A → A → Prop) [DecidableRel D]
    (double : ∀ i, 2 ≤ ((univ.erase i).filter (D i)).card) : Allowed D (choose D) := by
  classical
  obtain ⟨a,b,c,d,distinct,route⟩ := FourFinishGraph.after_double_domination D double
  let p : FourScan.Tuple := (a,b,c,d)
  have hp : FourScan.distinct p = true := by simpa [p,FourScan.distinct,FourFinishGraph.distinct] using distinct
  have mem (r : Rule) : (p,r) ∈ plans := by
    apply List.mem_flatMap.mpr
    exact ⟨p,FourScan.listed _ hp, by cases r <;> simp⟩
  have possible : ∃ z ∈ plans, Allowed D z := by
    rcases route with two|one|after
    · exact ⟨(p,.pair),mem _,hp,two⟩
    · exact ⟨(p,.one),mem _,hp,one⟩
    · exact ⟨(p,.ordered),mem _,hp,after⟩
  obtain ⟨w,hw,win⟩ := possible
  unfold choose
  cases eq : plans.find? (fun q => decide (Allowed D q)) with
  | none =>
    have lose := List.find?_eq_none.mp eq w hw
    simp [win] at lose
  | some z => simpa using List.find?_some eq

noncomputable def roles (q : FourScan.Tuple) : Equiv.Perm A :=
  if h : FourScan.distinct q = true then
    Equiv.ofBijective (FourScan.asFun q) ⟨FourSupport.injective_of_assignment (FourScan.assigned q h),
      fun j => ⟨(FourScan.assigned q h j).choose,(FourScan.assigned q h j).choose_spec.1⟩⟩
  else Equiv.refl _

theorem roles_ok (q : FourScan.Tuple) (h : FourScan.distinct q = true) (i : A) :
    roles q i = FourScan.asFun q i := by simp [roles,h]

/-- A suggested tie resolution is retained whenever every earlier chooser
received a preferred remaining piece. Otherwise find the first legal draft. -/
noncomputable def draft (v : A → A → ℝ) (hint : FourScan.Tuple) : FourScan.Tuple := by
  classical
  exact ((hint::FourScan.perms).find? (fun q =>
    decide (FourScan.distinct q = true ∧ FourOrder.Greedy v 4 (roles q)))).getD hint

theorem draft_ok (v : A → A → ℝ) (hint : FourScan.Tuple) :
    FourScan.distinct (draft v hint) = true ∧ FourOrder.Greedy v 4 (roles (draft v hint)) := by
  classical
  obtain ⟨p,g⟩ := FourOrder.exists_assignment v
  have bij (j : A) : ∃! i, p i = j := ⟨p.symm j,p.apply_symm_apply _,fun i h =>
    p.injective (h.trans (p.apply_symm_apply _).symm)⟩
  let q := FourScan.asTuple p
  have hd := FourScan.tuple_distinct p bij
  have eq : roles q = p := by
    ext i
    rw [roles_ok q hd,FourScan.asFun_tuple]
  have win : FourScan.distinct q = true ∧ FourOrder.Greedy v 4 (roles q) := ⟨hd,eq ▸ g⟩
  have mem : q ∈ hint::FourScan.perms := List.mem_cons_of_mem _ (FourScan.listed _ hd)
  unfold draft
  cases h : (hint::FourScan.perms).find? (fun z => decide (FourScan.distinct z = true ∧ FourOrder.Greedy v 4 (roles z))) with
  | none =>
    have fail := List.find?_eq_none.mp h q mem
    simp [win] at fail
  | some z => simpa using List.find?_some h
end AzizMackenzie.FourFinishChoice

