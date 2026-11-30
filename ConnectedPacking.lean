import ConnectedSurvey
namespace AzizMackenzie.ConnectedCuts
open Physical PhysicalTarget Target SuffixCut Set
variable {n : ℕ}

noncomputable def portions (i : Fin n) (t : ℝ) (xs : List (Physical.Cell n)) : ℕ :=
  (xs.map fun c => count i t [c]).sum

theorem estimated {p : Profile n} (i : Fin n) (t : ℝ) (pos : 0<t)
    (xs : List (Physical.Cell n)) (valid : TableValid (profileVal p) xs) :
    (portions i t xs:ℝ)*t ≤ amount i xs ∧
      amount i xs ≤ ((portions i t xs:ℝ)+(xs.length:ℝ))*t := by
  induction xs with
  | nil => simp [portions,amount]
  | cons c cs ih =>
    have vc := valid c List.mem_cons_self
    have nn : 0 ≤ amount i [c] := by
      simp only [amount,add_zero,vc.values i]
      exact (profileVal p i).nonneg vc.left vc.right vc.order
    have here := count_fits i pos [c] nn
    obtain ⟨lo,hi⟩ := ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))
    have size : portions i t (c::cs) = count i t [c]+portions i t cs := rfl
    simp only [size,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul]
    change _ ≤ c.cached i + amount i cs ∧ c.cached i + amount i cs ≤ _
    simp only [amount,add_zero,add_mul,one_mul] at here
    constructor <;> linarith

theorem pack_actual (p : Profile n) (i : Fin n) (t : ℝ) (pos : 0<t) (k : ℕ)
    (cells : List (Physical.Cell n)) (v : TableValid (profileVal p) cells)
    (waiting : k<n) (length : cells.length ≤ k+1) (held : ℝ) (heldGe : 0 ≤ held)
    (each : held ≤ (k:ℝ)*t) (cake : amount i cells + held = 3*(n:ℝ)*t) :
    n ≤ portions i t cells ∧ portions i t cells ≤ 3*n := by
  obtain ⟨low,high⟩ := estimated i t pos cells v
  constructor
  · by_contra! short
    have gap : portions i t cells + cells.length + k < 3*n := by omega
    have strict : ((portions i t cells:ℝ)+(cells.length:ℝ)+(k:ℝ))*t < (3*(n:ℝ))*t :=
      mul_lt_mul_of_pos_right (by exact_mod_cast gap) pos
    linarith
  · exact_mod_cast (le_of_mul_le_mul_right (by linarith : (portions i t cells:ℝ)*t ≤ (3*(n:ℝ))*t) pos)

theorem measured_gap_sum (p : Profile n) (i : Fin n) (hs : List (Point × Point))
    (cells : List (Physical.Cell n)) (valid : TableValid (profileVal p) cells)
    (eqs : cells.map Physical.Cell.ends = hs.map (fun g => (g.1.val,g.2.val))) :
    amount i cells = (hs.map fun g => (profileVal p i).mass g.1 g.2).sum := by
  have expand : amount i cells = ((cells.map Physical.Cell.ends).map (fun e => (profileVal p i).mass e.1 e.2)).sum := by
    clear eqs
    induction cells with
    | nil => rfl
    | cons c cs ih =>
      have good := valid c List.mem_cons_self
      change c.cached i + amount i cs = _ + _
      rw [good.values,ih (fun d hd => valid d (List.mem_cons_of_mem _ hd))]
      rfl
  rw [expand,eqs,List.map_map]
  rfl
end AzizMackenzie.ConnectedCuts



