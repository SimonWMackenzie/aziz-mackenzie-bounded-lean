import FourPhase

/-! Combine the four fixed-cutter phases. Domination acquired in an
earlier phase survives every subsequent subdivision of the residue. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace AzizMackenzie.FourPhases
open Target FourStage FourPhase FourLedger FourInventory FourSets
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table

structure State (P : Profile 4) (source : Table) (old : A → Table) (left : Table) (done : Finset A) : Prop where
  stage : Stage P source old left
  fair : Fair old
  doneAt : ∀ i ∈ done, Two old left i

theorem nonnegative {P : Profile 4} {source a left} (s : Stage P source a left) (i j : A) :
    0 ≤ raw a i j := by rw [s.measured]; exact MeasureTheory.measureReal_nonneg

theorem empty (P : Profile 4) (xs : Table) (v : Physical.TableValid (PhysicalTarget.profileVal P) xs)
    (o : IntervalLists.Ordered (ends xs)) : State P xs (fun _ => []) xs ∅ := by
  have no : region (fun _ => ([] : Table)) = ∅ := by simp [region,points,unionCells]
  refine ⟨⟨⟨fun _ => FourSets.measurable _,?_,rfl⟩,by simp [no],by simp [no],?_,?_,v,o⟩,
    fun _ _ => le_rfl,by simp⟩
  · simp [points,unionCells]
  · simp [raw,Physical.amount,points,unionCells]
  · simp [Physical.TableValid]

theorem advance {P : Profile 4} {src a left done c b r} (s : State P src a left done)
    (t : Done P c left b r) : State P src (append a b) r (insert c done) := by
  have oldEdge (i j : A) (aij : Dom a left i j) : Dom (append a b) r i j := by
    have charge := t.stage.charge s.stage.ordered s.stage.validLeft i j
    unfold Dom at *
    rw [raw_append,raw_append]
    linarith [nonnegative t.stage i i]
  have newEdge (i j : A) (bij : Dom b r i j) : Dom (append a b) r i j := by
    unfold Dom at *
    rw [raw_append,raw_append]
    linarith [s.fair i j]
  refine ⟨s.stage.compose t.stage,?_,?_⟩
  · intro i j; rw [raw_append,raw_append]; exact add_le_add (s.fair i j) (t.fair i j)
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · obtain ⟨j,k,n,jc,kc,d,e⟩ := t.two
      exact ⟨j,k,n,jc,kc,newEdge _ _ d,newEdge _ _ e⟩
    · obtain ⟨j,k,n,jc,kc,d,e⟩ := s.doneAt _ hi
      exact ⟨j,k,n,jc,kc,oldEdge _ _ d,oldEdge _ _ e⟩

def orderCutter (i : A) := Equiv.swap 3 i

structure Options where
  tie : A → I → Equiv.Perm A
  markOrder : A → Fin 2 → Equiv.Perm I
  proposed : A → Option FourScan.Candidate

def height (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => height k n + 225

noncomputable def run {k : ℕ} (options : Options) :
    (cs : List A) → (A → Table) → Table → ((A → Table) → Table → Program 4 k) → Program 4 (height k cs.length)
  | [], old, left, next => next old left
  | c::cs, old, left, next => FourPhase.run (orderCutter c) (options.tie c) (options.markOrder c)
    (options.proposed c) left (fun a r => run options cs (append old a) r next)

theorem run_ok {k : ℕ} (P : Profile 4) (opt : Options) (cs : List A)
    (src : Table) (old : A → Table) (left : Table) (done : Finset A)
    (s : State P src old left done) (next : (A → Table) → Table → Program 4 k)
    (post : ∀ a r, State P src a r (cs.toFinset ∪ done) → Verified P (next a r)) :
    Verified P (run opt cs old left next) := by
  induction cs generalizing old left done with
  | nil => exact post _ _ (by simpa using s)
  | cons c cs ih =>
    apply FourPhase.run_ok P _ _ _ _ _ _ s.stage.validLeft s.stage.ordered
    intro a r h
    have e : orderCutter c 3 = c := Equiv.swap_apply_left .. 
    rw [e] at h
    apply ih _ _ _ (advance s h)
    intro b l hs
    apply post
    simpa [Finset.union_insert] using hs

theorem cardinal (a : A → Table) (r : Table) (all : ∀ i, Two a r i) (i : A) [DecidablePred (Dom a r i)] :
    2 ≤ ((Finset.univ.erase i).filter (Dom a r i)).card := by
  classical
  obtain ⟨j,k,jk,ji,ki,domJ,domK⟩ := all i
  have sub : ({j,k} : Finset A) ⊆ (Finset.univ.erase i).filter (Dom a r i) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|km
    · simp [ji,domJ]
    · obtain rfl := Finset.mem_singleton.mp km
      simp [ki,domK]
  simpa [jk] using Finset.card_le_card sub

end AzizMackenzie.FourPhases

