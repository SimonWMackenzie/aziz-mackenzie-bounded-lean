import SubCoreBudget
import Mathlib.Data.List.ProdSigma

/-! Partial correctness of the interpreter's compilation. A successful
proof for a script covers every admissible physical reply at every mark.
The statement remembers the marking history for clients which carry old
records and benchmarks through a recursive subcall. -/
namespace AzizMackenzie.SubCoreMachine

open Target Records Records.ContestBatch
variable {n : ℕ} {R S : Type}

inductive Safe (v : Profile n) (tables : Id n → SuffixCut.Table n) (P : R → Prop) :
    Script n R → Prop
  | ok {r} (post : P r) : Safe v tables P (.ok r)
  | mark {m agents labels w f} (last : Id n → ℕ)
      (nodup : (agents.product labels).Nodup)
      (good : Sound w m last (RecordQuery.physical v tables))
      (new : ∀ q ∈ agents.product labels, q ∉ w.log.map Entry.pair)
      (rest : ∀ z, Sound z m last (RecordQuery.physical v tables) →
        z.log.map Entry.pair = (agents.product labels).reverse ++ w.log.map Entry.pair →
        ContestQuery.Pass (RecordQuery.physical v tables) m (agents.product labels) w z →
        Safe v tables P (f z)) : Safe v tables P (.mark m agents labels w f)

theorem Safe.bind {v : Profile n} {t : Id n → SuffixCut.Table n} {P : R → Prop} {Q : S → Prop}
    {x : Script n R} {f : R → Script n S} (h : Safe v t P x)
    (hf : ∀ r, P r → Safe v t Q (f r)) : Safe v t Q (x.bind f) := by
  induction h with
  | ok post => exact hf _ post
  | mark last nd good new rest ih => exact .mark last nd good new ih

theorem compile_ok {b} (v : Profile n) (tables : Id n → SuffixCut.Table n)
    (table : ∀ k, Physical.TableValid (PhysicalTarget.profileVal v) (tables k))
    (ord : ∀ k, IntervalLists.Ordered ((tables k).map Physical.Cell.ends))
    (error : Failure → Program n b) {P : R → Prop}
    (next : R → Program n b) (post : ∀ r, P r → Verified v (next r))
    {fuel} {x : Script n R} (height : Bounded fuel x) (safe : Safe v tables P x) :
    Verified v (compile tables error next fuel x) := by
  induction height with
  | ok k r =>
    cases safe with
    | ok h => rw [compile]; exact spare_ok _ (post r h)
  | fail => cases safe
  | @mark k m agents labels w f fit after ih =>
    cases safe with
    | mark last nd good new rest =>
      have pairCount : (agents.product labels).length = agents.length * labels.length :=
        List.length_product agents labels
      have fit' : (agents.product labels).length ≤ n*n := pairCount.trans_le fit
      rw [compile, dif_pos fit']
      apply spare_ok
      apply ContestQuery.run_history v tables m last table ord _ nd w good new
      intro z zv log hist
      exact ih z (rest z zv log hist)

end AzizMackenzie.SubCoreMachine
