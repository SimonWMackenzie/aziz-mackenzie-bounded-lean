import MainDispute
import MainWitness

namespace AzizMackenzie.MainSchedule
open Target Physical ExtractionMarks MeasuredExits

theorem Steps.split_append {n} {v : Profile n} {a b : List (Fin n)} {x y}
    (p : Steps v (a++b) x y) : ∃ z, Steps v a x z ∧ Steps v b z y := by
  induction a generalizing x with
  | nil => exact ⟨x,.nil _,p⟩
  | cons i a ih =>
    cases p with
    | cons h tail =>
      obtain ⟨z,one,two⟩ := ih tail
      exact ⟨z,.cons h one,two⟩

theorem Steps.all_shrink {n} {v : Profile n} (hn : 2≤n) (B : ℕ) {x y}
    (p : Steps v (repeated B) x y) (i : Fin n) :
    amount i y.remaining ≤ (1-2/(n:ℝ))^B * amount i x.remaining := by
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  have split : repeated (n:=n) B = pre.flatMap (List.replicate B) ++
      (List.replicate B i ++ post.flatMap (List.replicate B)) := by
    rw [repeated,eq,List.flatMap_append,List.flatMap_cons]
  rw [split] at p
  obtain ⟨z,l,after⟩ := p.split_append
  obtain ⟨t,block,rest⟩ := after.split_append
  have nn : (0:ℝ) ≤ 1-2/n := by
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ)<n)]; simpa
  exact (rest.mono i).trans ((block.block i B hn).trans
    (mul_le_mul_of_nonneg_left (l.mono i) (pow_nonneg nn B)))

theorem witness_ratio {n M : ℕ} {f : ℝ} {U : Fin n → ℝ} {job cand}
    (hn : 2≤n) (hf : 0≤f) (loss : (M:ℝ)*f < 1/2) (nn : ∀ i, 0≤U i)
    (w : Witness f U M job cand) {R : Table n} (sweep : ∀ i, amount i R ≤ f*U i) :
    ∃ i, amount i R ≤ (n:ℝ)*amount i cand.table := by
  obtain ⟨i,r,lower,sig⟩ := w.significant
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨i,Discrepancy.restored_dynamic_ratio (by positivity) hf (nn i) ?_ lower sig (sweep i)⟩
  nlinarith [mul_nonneg (show (0:ℝ) ≤ n-2 by linarith) (show 0≤1-(M:ℝ)*f by linarith)]

end AzizMackenzie.MainSchedule