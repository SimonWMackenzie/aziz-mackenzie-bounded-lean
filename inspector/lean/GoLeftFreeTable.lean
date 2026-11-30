import ExtractionRestoreSound
import GoLeftRun
namespace AzizMackenzie.GoLeftPhysical
open Target Physical PhysicalTarget IntervalLists SuffixCut ExtractionMarks PoolTables Set
variable {n : ℕ}

/-- The extraction pass gives a measured partition of its original residue.
The only rows returned by GoLeft are drawn from that original partition. -/
def foundation (rows : List (AssignedStrips n)) (tail : Table n) : List (Table n) :=
  (rows.flatMap fun r => r.bundles.map Bundle.table) ++ [tail]

def Anchored (original xs : Table n) : Prop :=
  ∀ c ∈ xs, ∃ d ∈ original, d.ends = c.ends

def present (xs : Table n) (c : Physical.Cell n) : Prop := ∃ d ∈ xs, d.ends = c.ends

noncomputable def recover (original xs : Table n) : Table n := by
  classical
  exact normalize (original.filter fun c => decide (present xs c))

theorem recover_geometry (original xs : Table n) (support : Anchored original xs) :
    area (recover original xs) = area xs := by
  classical
  unfold recover
  rw [geometry]
  ext z
  rw [area_mem_iff,area_mem_iff]
  constructor
  · rintro ⟨c,hc,hz⟩
    obtain ⟨d,hd,eq⟩ := of_decide_eq_true (List.mem_filter.mp hc).2
    exact ⟨d,hd,by simpa [cellArea,eq] using hz⟩
  · rintro ⟨c,hc,hz⟩
    obtain ⟨d,hd,eq⟩ := support c hc
    refine ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true ⟨c,hc,eq.symm⟩⟩,?_⟩
    simpa [cellArea,eq] using hz

theorem recover_sound (p : Profile n) (original xs : Table n)
    (good : TableValid (profileVal p) original)
    (sep : original.Pairwise (fun a b => Disjoint (cellArea a) (cellArea b))) :
    GoodTable p (recover original xs) := by
  classical
  unfold recover
  exact ⟨valid p _ (fun c hc => good c (List.mem_filter.mp hc).1),sorted _ (sep.sublist (List.filter_sublist ..))⟩

theorem supplied_foundation (p : Profile n) {f : ℝ} {jobs xs rows tail}
    (path : PassPath p f jobs [] xs (.success rows tail)) (v : GoodTable p xs) :
    let source := (foundation rows tail).flatten
    TableValid (profileVal p) source ∧ source.Pairwise (fun a b => Disjoint (cellArea a) (cellArea b)) := by
  obtain ⟨reported,last⟩ := path.tables (by simp) v
  have whole := path.custody (area xs) v.1 (initial_custody xs)
  have apart : ((foundation rows tail).map area).Pairwise Disjoint := by
    simpa [foundation,PassResult.bags,booked,List.map_flatMap,List.map_map,Function.comp_def] using whole.separate
  have sound (t : Table n) (ht : t ∈ foundation rows tail) : GoodTable p t := by
    rcases List.mem_append.mp ht with b|b
    · obtain ⟨r,hr,rIn⟩ := List.mem_flatMap.mp b
      obtain ⟨pack,m,rfl⟩ := List.mem_map.mp rIn
      exact (reported r hr).measured pack m
    · obtain rfl := List.mem_singleton.mp b
      exact last
  refine ⟨fun c hc => ?_,List.pairwise_flatten.mpr ⟨fun t ht => component_disjoint _ (sound t ht).2,?_⟩⟩
  · obtain ⟨t,ht,hc⟩ := List.mem_flatten.mp hc
    exact (sound t ht).1 c hc
  · exact (List.pairwise_map.mp apart).imp fun {a b} dis c hc d hd =>
      dis.mono (fun z hz => (area_mem_iff a z).mpr ⟨c,hc,hz⟩) (fun z hz => (area_mem_iff b z).mpr ⟨d,hd,hz⟩)

theorem Anchored.append {original xs ys : Table n} (a : Anchored original xs) (b : Anchored original ys) :
    Anchored original (xs++ys) := fun c hc => (List.mem_append.mp hc).elim (a c) (b c)

theorem Anchored.flatMap {A : Type*} {original : Table n} {xs : List A} {w : A → Table n}
    (h : ∀ a ∈ xs, Anchored original (w a)) : Anchored original (xs.flatMap w) := by
  intro c hc
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem Tables.freeze_anchored {J : Type*} [DecidableEq J] (t : Tables J n) (o : GoLeftControl.Orders n)
    (d : Fin n → ℕ) (who : Equiv.Perm (Fin n)) (old : Ledger J n) (keep removed feeRows : Finset J)
    (chosen : Option (Fin n)) (pay : Allocation n) {original : Table n} (prev : Anchored original old.unassigned)
    (strips : ∀ j k g, Anchored original (t.strip j k g)) :
    Anchored original (t.freeze o d who old keep removed feeRows chosen pay).unassigned := by
  apply prev.append
  apply Anchored.flatMap
  intro j _
  apply Anchored.flatMap
  intro k _
  apply Anchored.flatMap
  exact fun g _ => strips j k g
end AzizMackenzie.GoLeftPhysical

