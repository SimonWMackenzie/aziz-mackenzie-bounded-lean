import FourPhase

/-! Which parts of a candidate mark can enter a later allocation?
All six positions determine the ordering. Only the runner-up on either
contested label contributes a new physical boundary. -/
namespace AzizMackenzie.FourView
open FourSnapshot FourRoundQueries FourSelect
abbrev A := Fin 4
abbrev I := Fin 3
abbrev J := Fin 2
abbrev R := Physical.Result 4
abbrev Shape := FourShape.Shape
abbrev Table := FourMarks.Table

structure Same (x y : Data) : Prop where
  role : x.role = y.role
  amounts : FourExternal.values x = FourExternal.values y
  wholes : FourExternal.full x = FourExternal.full y
  assigned : physicalAward x = physicalAward y
  left : residue x = residue y

theorem ordering (S : Finset I) (x y : I → R) (tie : Equiv.Perm I)
    (pos : ∀ i, FourMarks.pos (x i) = FourMarks.pos (y i)) :
    FourRunner.winner S x tie = FourRunner.winner S y tie ∧
      FourRunner.runner S x tie = FourRunner.runner S y tie := by
  have equal : FourRunner.priority x tie = FourRunner.priority y tie := by
    funext i; unfold FourRunner.priority; rw [pos]
  simp only [FourRunner.winner,FourRunner.runner,equal,and_self]

noncomputable def selected (rank : I → A → Score) (s : Shape) (order : J → Equiv.Perm I)
    (f : I → J → R) (j : J) : I :=
  match slot s j with
  | none => 0
  | some a => FourRunner.runner (FourTrace.pool rank s a) (fun i => f i j) (order j)

theorem image (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (order : J → Equiv.Perm I)
    (ls : List Table) (s : Shape) (p q : I → J → R)
    (hpos : ∀ i j, FourMarks.pos (p i j) = FourMarks.pos (q i j))
    (held : ∀ j, p (selected (score role tie ls) s order p j) j =
      q (selected (score role tie ls) s order p j) j) :
    Same (⟨role,tie,order,ls,s,six p⟩ : Data) ⟨role,tie,order,ls,s,six q⟩ := by
  let x : Data := ⟨role,tie,order,ls,s,six p⟩
  let y : Data := ⟨role,tie,order,ls,s,six q⟩
  have atSix (f : I → J → R) (i : I) (j : J) : FourTrace.observed (six f) i j = f i j := by
    fin_cases i <;> fin_cases j <;> rfl
  have eq (a : A) (j : J) := ordering (FourTrace.pool (score role tie ls) s a)
    (fun i => p i j) (fun i => q i j) (order j) (fun i => hpos i j)
  have wins : x.win = y.win := by
    funext a j; simpa only [x,y,Data.win,Data.ranks,atSix] using (eq a j).1
  have seconds : x.second = y.second := by
    funext a j; simpa only [x,y,Data.second,Data.ranks,atSix] using (eq a j).2
  have joint (a : A) (j : J) (hj : slot s j = some a) :
      FourTrace.held (score role tie ls) (six p) (order j) s a j =
        FourTrace.held (score role tie ls) (six q) (order j) s a j := by
    simp only [FourTrace.held,atSix,←(eq a j).2]
    simpa only [selected,hj] using held j
  have cuts : x.cut = y.cut := by
    funext a
    change FourCrop.crop _ _ _ _ _ _ = FourCrop.crop _ _ _ _ _ _
    unfold FourCrop.crop
    by_cases l : slot s 0 = some a
    · simpa only [x,y,Data.ranks,l,if_true] using joint a 0 l
    · by_cases r : slot s 1 = some a
      · simpa only [x,y,Data.ranks,l,r,if_true,if_false] using joint a 1 r
      · simp only [x,y,Data.ranks,l,r,if_false]
  have value : x.v = y.v := by unfold Data.v; rw [cuts]
  have watched : FourSelect.watched x = FourSelect.watched y := by
    unfold FourSelect.watched; rw [wins]
  have historic : historical x = historical y := by
    unfold historical; rw [wins,seconds,value] <;> rfl
  have allocated : allocate x = allocate y := by unfold allocate; rw [watched,historic,value]
  refine ⟨rfl,?_,?_,?_,?_⟩
  · change FourExternal.values x = FourExternal.values y
    unfold FourExternal.values; rw [value,allocated]
  · change FourExternal.full x = FourExternal.full y
    unfold FourExternal.full; rw [allocated]
  · change physicalAward x = physicalAward y
    unfold physicalAward; rw [allocated,cuts]
  · change residue x = residue y
    unfold residue; rw [cuts]

theorem conserved (X Y : A → Data) (h : ∀ t, Same (X t) (Y t))
    (role : Equiv.Perm A) (hint : Option FourScan.Candidate) :
    FourPhase.corrected X role hint = FourPhase.corrected Y role hint := by
  have amounts : (fun t => FourExternal.values (X t)) = (fun t => FourExternal.values (Y t)) :=
    funext fun t => (h t).amounts
  have whole : (fun t => FourExternal.full (X t)) = (fun t => FourExternal.full (Y t)) :=
    funext fun t => (h t).wholes
  unfold FourPhase.corrected FourLedger.decision
  rw [(h 3).left,amounts,whole]
  unfold FourLedger.retained FourLedger.share
  simp only [fun t => (h t).assigned,fun t => (h t).role]

end AzizMackenzie.FourView


