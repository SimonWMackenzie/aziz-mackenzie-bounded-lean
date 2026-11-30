import WitnessPreference
import WitnessMeasures
import ConnectedProtocol

/-! Fixed positive piecewise-constant profiles attaining at least (n−2)(n+1)
physical queries inside the concrete root SubCore interpreter. -/
namespace AzizMackenzie.WitnessPopulation
open Target SubCoreMachine WitnessCost ConnectedCuts Physical

noncomputable def tables (m : ℕ) : A m → SuffixCut.Table (m+2) := fun k => [cells k]

noncomputable def hardTree (m : ℕ) :=
  ConnectedCuts.present (cutter m) (tables m) (.done (k:=0) (fun _ => [])) (fun _ => .done (fun _ => []))

theorem supplied (m : ℕ) : Supplied (profile m) (cutter m) (tables m) (width m) := by
  constructor
  · intro k c hc
    change c∈[cells k] at hc
    simpa only [List.mem_singleton.mp hc] using measured k
  · intro k; exact Nat.le_refl 1
  · intro j k diff
    change Disjoint (Set.Ioc (lo j) (hi j) ∪ ∅) (Set.Ioc (lo k) (hi k) ∪ ∅)
    simpa only [Set.union_empty] using slots_apart diff
  · intro k
    simp [tables,cells,amount,weight]

theorem program_runs (m : ℕ) : ∃ q a, Runs (profile m) (hardTree m) q a := by
  let terminal : QueryPost.Terminal := fun _ _ => True
  apply QueryPost.exists_run (Q:=terminal)
  apply QueryPost.Rules.AzizMackenzie.ConnectedCuts.present_ok terminal (profile m) (by omega)
    (cutter m) (tables m) (width m) (supplied m)
  exact fun _ _ => True.intro

theorem pays_opening {m : ℕ} (pos : 0 < m) : Pays (m*(m+2+1)) (hardTree m) := by
  let w := initialWorld (cells (m:=m))
  let f := frame m
  let ch := SubCoreMachine.run (n:=m+2) m
  have who (i : A m) (nc : i≠cutter m) :
      favorite w i f.margin f.labels = some (top i) :=
    choice _ _ (width_pos m) (fun _ _ => rfl) _ nc
  have oldf (i : A m) (hi : i∈old m) : favorite w i f.margin f.labels = some i := by
    have cl : i≠cutter m := fun e => cutter_not m (e ▸ hi)
    simpa [top,(old_mem _).mp hi] using who i cl
  have ld : last m ≠ cutter m := fun e => by have := congrArg Fin.val e; simp [last,cutter] at this
  have lastF : favorite w (last m) f.margin f.labels = some (zero m) := by
    simpa [top,last] using who (last m) ld
  have count : (old m).length = m := by simp [old]
  obtain ⟨others,order⟩ := old_head pos
  have prog : SubCoreMachine.run (m+1) w f =
      (stage ch w f w (holds m) (last m)).bind (stages ch w f []) := by
    rw [SubCoreMachine.run]
    change stages ch w f (rootRequest (cutter m)).agents ⟨w,[]⟩ = _
    rw [agents,take_favorites ch w f (old m) [last m] [] (distinct m) (by simp) oldf,List.append_nil]
    rfl
  have hlen : (zero m :: (others++[last m])).length=m+1 := by
    rw [show zero m::(others++[last m])=(old m)++[last m] by rw [order]; rfl]
    simp [count]
  have players : f.agents.filter (fun i => i==last m || hasAgent (holds m) i) = zero m::(others++[last m]) := by
    rw [active,order]; rfl
  have fits : (zero m::(others++[last m])).length*(old m).length≤(m+2)*(m+2) := by rw [hlen,count]; nlinarith
  have opens := first_contest (b:=0) (R:=SubCoreMachine.Reply (m+2)) (cells (m:=m)) w f ch (holds m) (last m) (zero m) (zero m) lastF
    ((occupied_holds _).mpr (zero_in pos)) rfl (others++[last m]) players (old m) (held_labels m)
    (distinct m) fits (initial_fresh _ _ (width_pos m) pos (fun _ _ => rfl))
  have many : 0<passes (m+2) ((m+2)-1) := by rw [show m+2-1=m+1 by omega,passes]; positivity
  obtain ⟨fuel,hf⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt many)
  unfold hardTree ConnectedCuts.present
  rw [hf]
  change Pays _ (compile (tables m) _ _ (fuel+1) (SubCoreMachine.run (m+1) w f))
  rw [prog]
  simpa only [count] using (opens _ _ fuel _)

theorem subcore_lower {n : ℕ} (pop : 4≤n) :
    ∃ (v : Profile n) (c : Fin n) (t : Fin n → SuffixCut.Table n) (q : ℕ) (a : Allocation n),
      (∀ i, Physical.TableValid (PhysicalTarget.profileVal v) (t i)) ∧
      Runs v (ConnectedCuts.present c t (.done (k:=0) (fun _ => [])) (fun _ => .done (fun _ => []))) q a ∧
      (n-2)*(n+1)≤q ∧ n^2≤2*q := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨q,a,r⟩ := program_runs m
  have paid := charged r _ (pays_opening (m:=m) (by omega))
  exact ⟨profile m,cutter m,tables m,q,a,(supplied m).valid,r,by simpa using paid,by nlinarith⟩

#print axioms subcore_lower
end AzizMackenzie.WitnessPopulation

