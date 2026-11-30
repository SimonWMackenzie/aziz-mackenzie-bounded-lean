import GoLeftControl
namespace AzizMackenzie.GoLeftControl
open scoped BigOperators
variable {n : ℕ}

theorem Orders.shortLists (o : Orders n) (k : Fin n) :
    (o.names k).length ≤ n-1 := by
  classical
  have subset : (o.names k).toFinset ⊆ Finset.univ.erase k := by
    intro i hi
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact o.no_owner _ (List.mem_toFinset.mp hi)
  have le := Finset.card_le_card subset
  simpa [List.toFinset_card_of_nodup (o.unique k)] using le

noncomputable def Plan.group {o : Orders n} {h d} (p : Plan o h d) : Finset (Fin n) :=
  insert p.exitLabel (o.names p.exitLabel).toFinset

theorem Plan.group_nonempty {o : Orders n} {h d} (p : Plan o h d) : p.group.Nonempty :=
  ⟨p.exitLabel, Finset.mem_insert_self _ _⟩

theorem Plan.group_small {o : Orders n} {h d} (p : Plan o h d) : p.group.card < n := by
  have miss : p.exitLabel ∉ (o.names p.exitLabel).toFinset := by
    simpa using o.no_owner p.exitLabel
  rw [group, Finset.card_insert_of_notMem miss, List.toFinset_card_of_nodup (o.unique _)]
  have short := p.exitShort
  omega

theorem Plan.group_spec {o : Orders n} {h d} (p : Plan o h d) (a : Fin n) :
    a ∈ p.group ↔ a = p.exitLabel ∨ a ∈ o.names p.exitLabel := by
  simp [group]

noncomputable def startPlan (o : Orders n) : Plan o (Equiv.refl _) (fun _ => 0) :=
  makePlan o (Equiv.refl _) (fun _ => 0) (fun _ => Nat.zero_le _)

theorem startPlan_steps (o : Orders n) : (startPlan o).steps ≤ n*(n-1) := by
  apply (startPlan o).steps_le.trans
  calc
    remaining o (fun _ => 0) ≤ ∑ _ : Fin n, (n-1) := by
      apply Finset.sum_le_sum
      intro i _
      simpa using o.shortLists i
    _ = _ := by simp

end AzizMackenzie.GoLeftControl
