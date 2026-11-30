import Graph

/-! The cyclic graph edges license exactly the transfers made by the associated
permutation. The unfinished holder who receives a label is its unique extractor. -/

namespace AzizMackenzie.Graph

variable {A K : Type*}

private theorem head_representation (c : Cycle A) (i : A) :
    i ∈ c → ∃ tail : List A, c = ↑(i :: tail) := by
  refine Quot.inductionOn c ?_
  intro l hi
  change i ∈ l at hi
  obtain ⟨left, right, hr⟩ := List.mem_iff_append.mp hi
  subst l
  refine ⟨right ++ left, ?_⟩
  exact Cycle.coe_eq_coe.mpr (List.isRotated_append (l := left) (l' := i :: right))

/-- The receiver of every label on the cycle has an actual directed edge to
its former holder. This includes singleton cycles. -/
theorem rotation_admissible (edge : A → A → Prop) (c : Cycle A) (distinct : c.Nodup)
    (arcs : c.Chain (fun u v => edge v u)) (i : A) (hi : i ∈ c) :
    edge (rotation c distinct i) i := by
  classical
  obtain ⟨tail, rfl⟩ := head_representation c i hi
  rw [rotation_on_cycle _ distinct i hi]
  cases tail with
  | nil =>
    change edge (List.next [i] i (by simp)) i
    rw [List.next_singleton]
    exact (Cycle.chain_singleton (fun u v => edge v u) i).mp arcs
  | cons j rest =>
    change edge (List.next (i :: j :: rest) i (by simp)) i
    rw [List.next_cons_cons_eq]
    exact (List.isChain_cons_cons.mp ((Cycle.chain_coe_cons _ _ _).mp arcs)).1

/-- After cycling, the new holder of an unfinished label in the cycle is
the agent who offered its current prefix. -/
theorem unfinished_exchange_holder (holder : K ≃ A) (rank : K → ℕ)
    (cap : ℕ) (offer : K → A) (c : Cycle A) (distinct : c.Nodup)
    (arcs : c.Chain (fun u v => points holder rank cap offer v u))
    (k : K) (active : holder k ∈ c) (live : rank k < cap) :
    (holder.trans (rotation c distinct)) k = offer k := by
  have allowed := rotation_admissible _ c distinct arcs (holder k) active
  simpa [points, Nat.not_le_of_lt live] using allowed

#print axioms unfinished_exchange_holder
end AzizMackenzie.Graph
