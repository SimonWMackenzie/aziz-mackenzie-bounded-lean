import FourCompactCore
import FourPhases

/-! Use the deferred-mark Core in every phase, keeping the correction,
physical awards, cut choices and domination argument unchanged. -/
namespace AzizMackenzie.FourCompactPhases
open Target FourSelect FourSnapshot FourStage FourPhase FourSequence FourLedger FourView FourPhases
abbrev A := Fin 4
abbrev I := Fin 3
abbrev J := Fin 2
abbrev Table := FourMarks.Table

noncomputable def five {k} (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (order : J → Equiv.Perm I)
    (hint : Option FourScan.Candidate) (xs : Table) (next : (A → Table) → Table → Program 4 k) :
    Program 4 (k+120) :=
  FourCompactCore.run role tie order xs fun a => FourCompactCore.run role tie order (residue a) fun b =>
  FourCompactCore.run role tie order (residue b) fun c => FourCompactCore.run role tie order (residue c) fun d =>
  FourCompactCore.run role tie order (residue d) fun e =>
    next (append (corrected (rows a b c d) role hint) (physicalAward e)) (residue e)

theorem five_ok {k} (P : Profile 4) (role : Equiv.Perm A) (tie : I → Equiv.Perm A) (order : J → Equiv.Perm I)
    (hint : Option FourScan.Candidate) (xs : Table) (next : (A → Table) → Table → Program 4 k)
    (v : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (o : IntervalLists.Ordered (xs.map Physical.Cell.ends))
    (post : ∀ a r, Done P (role 3) xs a r → Verified P (next a r)) :
    Verified P (five role tie order hint xs next) := by
  apply FourCompactCore.run_ok P role tie order _ _ v o
  intro a ya ha ca
  rw [ha.left]
  apply FourCompactCore.run_ok P role tie order _ _ ca.physical.validLeft ca.physical.ordered
  intro b yb hb cb
  rw [hb.left]
  apply FourCompactCore.run_ok P role tie order _ _ cb.physical.validLeft cb.physical.ordered
  intro c yc hc cc
  rw [hc.left]
  apply FourCompactCore.run_ok P role tie order _ _ cc.physical.validLeft cc.physical.ordered
  intro d yd hd cd
  rw [hd.left]
  apply FourCompactCore.run_ok P role tie order _ _ cd.physical.validLeft cd.physical.ordered
  intro e ye he ce
  apply post
  have equal (t : A) : Same (rows a b c d t) (rows ya yb yc yd t) := by fin_cases t <;> assumption
  rw [conserved _ _ equal role hint,he.assigned,he.left]
  exact phase P role (rows ya yb yc yd) hint xs ye ca cb cc cd ce

def depth (k : ℕ) : ℕ → ℕ | 0 => k | n+1 => depth k n + 120

noncomputable def run {k} (opt : Options) :
    (cs : List A) → (A → Table) → Table → ((A → Table) → Table → Program 4 k) → Program 4 (depth k cs.length)
  | [], old, left, next => next old left
  | c::cs, old, left, next => five (orderCutter c) (opt.tie c) (opt.markOrder c) (opt.proposed c)
    left (fun a r => run opt cs (append old a) r next)

theorem run_ok {k} (P : Profile 4) (opt : Options) (cs : List A)
    (src : Table) (old : A → Table) (left : Table) (done : Finset A)
    (s : State P src old left done) (next : (A → Table) → Table → Program 4 k)
    (post : ∀ a r, State P src a r (cs.toFinset ∪ done) → Verified P (next a r)) :
    Verified P (run opt cs old left next) := by
  induction cs generalizing old left done with
  | nil => exact post _ _ (by simpa using s)
  | cons c cs ih =>
    apply five_ok P _ _ _ _ _ _ s.stage.validLeft s.stage.ordered
    intro a r h
    have e : orderCutter c 3 = c := Equiv.swap_apply_left ..
    rw [e] at h
    apply ih _ _ _ (advance s h)
    intro b l hs; apply post; simpa [Finset.union_insert] using hs
end AzizMackenzie.FourCompactPhases

