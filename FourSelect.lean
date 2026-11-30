import FourSnapshot

/-! Physical award and physical remainder as functions of the query answers.
The first candidate is the stated rightmost/runner-up allocation. -/
namespace AzizMackenzie.FourSelect
open Target FourSnapshot FourRoundQueries FourCoordinates
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Shape := FourShape.Shape
abbrev Table := FourMarks.Table

def kind : Shape → FourDecision.Kind
  | .direct => .direct | .single _ => .one | .double _ _ => .two

noncomputable def watched (x : Data) : List I :=
  match x.shape with
  | .double a b => [x.win a 0,x.win b 1]
  | _ => []

noncomputable def historical (x : Data) : A → A := by
  classical
  let nomination (i : I) : A := match x.shape with
    | .direct => FourShape.favorite x.ranks i
    | .single a => if i = x.win a 0 then 0 else x.want i
    | .double a b =>
      let l := x.win a 0
      let r := x.win b 1
      let takeA := toLex (x.v l.castSucc 1, x.tie l b) ≤
          (toLex (x.v l.castSucc 0, x.tie l a) : ℝ ×ₗ A)
      let left := if l = r ∧ ¬ takeA then x.second a 0 else l
      let right := if l = r ∧ takeA then x.second b 1 else r
      if i = left then 0 else if i = right then 1 else x.want i
  let missing := ((List.finRange 4).find? (fun a => decide (∀ i, nomination i ≠ a))).getD 0
  exact Fin.lastCases missing nomination

noncomputable def allocate (x : Data) : A → A :=
  FourDecision.select x.v (kind x.shape) (watched x) (historical x)

noncomputable def physicalAward (x : Data) (i : A) : Table :=
  (x.cut (labels x.shape (allocate x (x.role.symm i)))).right

noncomputable def residue (x : Data) : Table :=
  (List.finRange 4).flatMap fun j => (x.cut j).left

private theorem direct (P : Profile 4) (x : Data) (h : x.Realized P) (eq : x.shape = .direct) :
    ∃ p, FourDecision.Good x.v .direct [] p := by
  have wants : x.want = FourShape.favorite x.ranks := by
    funext i
    change (labels x.shape).symm (fallback x.shape x.ranks i) = FourShape.favorite x.ranks i
    rw [eq]
    rfl
  have original := h.pattern
  rw [eq] at original
  apply FourDecision.direct_exists x.v x.want (wants ▸ original)
  · intro i j
    apply x.best_whole
    simp [eq,wholes]
  · intro j k
    apply x.cutter_whole P h
    simp [eq,wholes]

private theorem single (P : Profile 4) (x : Data) (h : x.Realized P) (a : A)
    (eq : x.shape = .single a) : ∃ p, FourDecision.Good x.v .one [] p := by
  have pick : slot x.shape 0 = some a := by simp [eq,slot]
  have coord : labels x.shape 0 = a := by rw [eq,single_zero]
  let c := x.contest P h 0 a 0 pick coord
  let c' : FourAward.Contest (fun i => x.v i.castSucc) (fun i => x.v i.castSucc (x.want i)) 0 :=
    { winner := c.winner, second := c.second, distinct := c.distinct
      winFloor := (x.own_whole _).trans_le c.winFloor
      secondEq := c.secondEq.trans (x.own_whole _).symm
      others := fun i ne => (c.others i ne).trans_eq (x.own_whole _).symm }
  have order (k : A) (ne : k ≠ 0) : labels x.shape k ∈ wholes x.shape := by
    rw [eq]; exact single_whole a k ne
  apply FourDecision.single_exists x.v x.want _ (fun i k nk => x.best_whole i k (order k nk)) c' _
    (fun j k nk => x.cutter_whole P h j k (order k nk))
  · intro i e
    have mem := choice_whole x.role x.tie x.grid x.shape i
    change labels x.shape (x.want i) ∈ wholes x.shape at mem
    rw [e,coord,eq] at mem
    simpa [wholes] using mem
  · intro i j iw jw ij e
    have pattern := h.pattern
    rw [eq] at pattern
    have marks := x.rightmost_marks a 0 {a} h.pattern pick (fun k hn => by
      rw [eq]; simpa [wholes] using hn)
    have different := pattern.2 _ marks i j iw jw ij
    apply different
    have z := congrArg (labels x.shape) e
    change labels x.shape ((labels x.shape).symm (fallback x.shape x.ranks i)) =
      labels x.shape ((labels x.shape).symm (fallback x.shape x.ranks j)) at z
    simpa only [Equiv.apply_symm_apply,eq] using z

private theorem double (P : Profile 4) (x : Data) (h : x.Realized P) (a b : A)
    (eq : x.shape = .double a b) :
    ∃ p, FourDecision.Good x.v .two [x.win a 0,x.win b 1] p := by
  have shape := h.pattern
  rw [eq] at shape
  have ne : a ≠ b := shape.1
  let c := x.contest P h 0 a 0 (by simp [eq,slot]) (by rw [eq,double_zero a b ne])
  let d := x.contest P h 1 b 1 (by simp [eq,slot]) (by rw [eq,double_one])
  have wh (j : A) (n0 : j ≠ 0) (n1 : j ≠ 1) : labels x.shape j ∈ wholes x.shape := by
    rw [eq]; exact double_whole a b j ne n0 n1
  have h2 := wh 2 (by decide) (by decide)
  have h3 := wh 3 (by decide) (by decide)
  apply FourDecision.double_exists x.v x.t c d _ (fun j => x.cutter_whole P h j 2 h2)
    (le_antisymm (x.cutter_whole P h 2 3 h3) (x.cutter_whole P h 3 2 h2))
  intro i
  have full := choice_whole x.role x.tie x.grid x.shape i
  change labels x.shape (x.want i) ∈ wholes x.shape at full
  have w0 : x.want i ≠ 0 := by
    intro e
    rw [e,eq,double_zero a b ne] at full
    simpa [wholes] using full
  have w1 : x.want i ≠ 1 := by
    intro e
    rw [e,eq,double_one] at full
    simpa [wholes] using full
  have cases : x.want i = 2 ∨ x.want i = 3 := by
    generalize e : x.want i = k at *
    fin_cases k <;> simp_all
  have at2 := (x.best_whole i 2 h2).trans_eq (x.own_whole i)
  have at3 := (x.best_whole i 3 h3).trans_eq (x.own_whole i)
  apply le_antisymm _ (max_le at2 at3)
  rw [←x.own_whole i]
  rcases cases with h|h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

theorem allocation_ok (P : Profile 4) (x : Data) (h : x.Realized P) :
    FourDecision.Good x.v (kind x.shape) (watched x) (allocate x) := by
  apply FourDecision.select_ok
  cases eq : x.shape with
  | direct => simpa [watched,eq,kind] using direct P x h eq
  | single a => simpa [watched,eq,kind] using single P x h a eq
  | double a b => simpa [watched,eq,kind] using double P x h a b eq

/-- One historical Core call on the actual ordered remainder. -/
noncomputable def run {k : ℕ} (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (markOrder : Fin 2 → Equiv.Perm I) (xs : Table)
    (next : Data → (A → Table) → Table → Program 4 k) :=
  FourRoundQueries.run role tie xs (fun ls s rs =>
    let x : Data := ⟨role,tie,markOrder,ls,s,rs⟩
    next x (physicalAward x) (residue x))

theorem run_ok {k : ℕ} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A)
    (markOrder : Fin 2 → Equiv.Perm I) (xs : Table)
    (good : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (ord : IntervalLists.Ordered (xs.map Physical.Cell.ends))
    (next : Data → (A → Table) → Table → Program 4 k)
    (post : ∀ x : Data, x.Realized P → FourDecision.Good x.v (kind x.shape) (watched x)
        (allocate x) → Verified P (next x (physicalAward x) (residue x))) :
    Verified P (run role tie markOrder xs next) := by
  apply FourRoundQueries.run_ok P role tie xs good ord
  intro ls s rs len chain shape seen
  let x : Data := ⟨role,tie,markOrder,ls,s,rs⟩
  have h := Data.from_grid P x xs ord len chain shape seen
  exact post x h (allocation_ok P x h)
end AzizMackenzie.FourSelect

