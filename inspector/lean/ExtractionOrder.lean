import ExtractionTables

namespace AzizMackenzie.ExtractionMarks
open IntervalLists Physical SuffixCut

/-- Chronological physical splits, including empty intervals at retained marks. -/
inductive PartitionChain : List Interval → List (List Interval) → List Interval → Prop where
  | stop (xs) : PartitionChain xs [] xs
  | cut {xs l r pieces tail} (p : Partition xs l r) (rest : PartitionChain r pieces tail) :
      PartitionChain xs (l::pieces) tail

theorem PartitionChain.lower {xs pieces tail} (c : PartitionChain xs pieces tail) (x : ℝ)
    (lower : ∀ t ∈ xs, x ≤ t.1) : ∀ t ∈ pieces.flatten ++ tail, x ≤ t.1 := by
  induction c with
  | stop xs => simpa using lower
  | @cut xs l r pieces tail p rest ih =>
    have low := p.lowerBound x lower
    simp only [List.flatten_cons,List.append_assoc,List.mem_append]
    intro t ht
    rcases ht with ht|ht
    · exact low t (List.mem_append_left _ ht)
    · exact ih (fun q hq => low q (List.mem_append_right _ hq)) t (List.mem_append.mpr ht)

theorem PartitionChain.ordered {xs pieces tail} (c : PartitionChain xs pieces tail)
    (ord : Ordered xs) : Ordered (pieces.flatten ++ tail) := by
  induction c with
  | stop xs => simpa using ord
  | @cut xs l r pieces tail p rest ih =>
    have o := List.pairwise_append.mp (p.ordered ord)
    simp only [List.flatten_cons,List.append_assoc]
    apply List.pairwise_append.mpr
    exact ⟨o.1,ih o.2.1,fun a ha => rest.lower a.2 (o.2.2 a ha)⟩

/-- The interval-list partition of a split can be proved before any valuations
are known. This includes a zero-valued mark and every mark in a physical gap. -/
theorem split_partition (x : ℝ) (cash : Fin n → ℝ) (xs : Table n) :
    Partition (xs.map Cell.ends) ((MarkedGeometry.splitAt x cash xs).1.map Cell.ends)
      ((MarkedGeometry.splitAt x cash xs).2.map Cell.ends) := by
  induction xs with
  | nil => exact .start []
  | cons c cs ih =>
    by_cases front : x ≤ c.ends.1
    · simpa [MarkedGeometry.splitAt,front] using Partition.start ((c::cs).map Cell.ends)
    · by_cases past : c.ends.2 < x
      · simpa [MarkedGeometry.splitAt,front,past] using Partition.pass c.ends ih
      · simpa [MarkedGeometry.splitAt,front,past] using
          Partition.inside c.ends.1 x c.ends.2 (cs.map Cell.ends)
            (le_of_lt (lt_of_not_ge front)) (le_of_not_gt past)

theorem carve_chain (u : Fin n → ℝ) (xs : Table n) (ms : List (Mark n)) :
    PartitionChain (xs.map Cell.ends)
      ((carve u xs ms).1.map (fun b => b.table.map Cell.ends))
      ((carve u xs ms).2.map Cell.ends) := by
  induction ms generalizing xs with
  | nil => exact .stop _
  | cons m ms ih =>
    exact .cut (split_partition m.endpoint (fun j => u j - m.values j) xs) (ih _)

theorem carve_ordered (u : Fin n → ℝ) (xs : Table n)
    (o : Ordered (xs.map Cell.ends)) (ms : List (Mark n)) :
    Ordered (((carve u xs ms).1.map (fun b => b.table.map Cell.ends)).flatten ++
      ((carve u xs ms).2.map Cell.ends)) := (carve_chain u xs ms).ordered o

end AzizMackenzie.ExtractionMarks

