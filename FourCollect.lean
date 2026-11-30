import FourProbe
import FourRoundQueries

/-! Six candidate positions are sufficient before selecting the retained
boundaries. Each candidate is issued as one physical Cut at most. -/
namespace AzizMackenzie.FourCollect
open Target FourProbe FourMarks
abbrev A := Fin 4
abbrev I := Fin 3
abbrev J := Fin 2

noncomputable def rem (q : Request) := Physical.amount q.agent q.piece - q.threshold
def Valid (P : Profile 4) (q : Request) (p : Probe) := Good P q.agent q.piece (rem q) p

noncomputable def mark {k} (q : Request) (next : Probe → Program 4 k) :=
  FourProbe.run q.agent q.piece (rem q) next

theorem mark_ok {k} (P : Profile 4) (q : Request) (legal : Legal P q)
    (next : Probe → Program 4 k) (post : ∀ u, Valid P q u → Verified P (next u)) : Verified P (mark q next) :=
  FourProbe.run_ok P _ _ _ legal.1 (sub_nonneg.mpr legal.2.2.2) (sub_le_self _ legal.2.2.1) _ post

noncomputable def collect {k} (qs : I → J → Request) (next : (I → J → Probe) → Program 4 k) :
    Program 4 (k+6) :=
  mark (qs 0 0) fun p00 =>
  mark (qs 1 0) fun p10 =>
  mark (qs 2 0) fun p20 =>
  mark (qs 0 1) fun p01 =>
  mark (qs 1 1) fun p11 =>
  mark (qs 2 1) fun p21 =>
  next ![![p00,p01],![p10,p11],![p20,p21]]

theorem collect_ok {k} (P : Profile 4) (qs : I → J → Request) (legal : ∀ i j, Legal P (qs i j))
    (next : (I → J → Probe) → Program 4 k)
    (post : ∀ f, (∀ i j, Valid P (qs i j) (f i j)) → Verified P (next f)) :
    Verified P (collect qs next) := by
  apply mark_ok P _ (legal 0 0)
  intro p00 h00
  apply mark_ok P _ (legal 1 0)
  intro p10 h10
  apply mark_ok P _ (legal 2 0)
  intro p20 h20
  apply mark_ok P _ (legal 0 1)
  intro p01 h01
  apply mark_ok P _ (legal 1 1)
  intro p11 h11
  apply mark_ok P _ (legal 2 1)
  intro p21 h21
  apply post
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

theorem answered (P : Profile 4) (q : Request) (l : Legal P q) (p : Probe) (h : Valid P q p) :
    Answered P q (actual P p) := by
  refine ⟨h.physical,?_,FourMarks.physical_values P l.1 h.physical l.2.1⟩
  rw [h.physical.suffix_value,rem]; ring

theorem six_answered (P : Profile 4) (qs : I → J → Request) (f : I → J → Probe)
    (l : ∀ i j, Legal P (qs i j)) (h : ∀ i j, Valid P (qs i j) (f i j)) :
    List.Forall₂ (Answered P) (FourRoundQueries.six qs) (FourRoundQueries.six (fun i j => actual P (f i j))) :=
  .cons (answered P _ (l _ _) _ (h _ _)) (.cons (answered P _ (l _ _) _ (h _ _))
    (.cons (answered P _ (l _ _) _ (h _ _)) (.cons (answered P _ (l _ _) _ (h _ _))
      (.cons (answered P _ (l _ _) _ (h _ _)) (.cons (answered P _ (l _ _) _ (h _ _)) .nil)))))

end AzizMackenzie.FourCollect
