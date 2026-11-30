import FourMarks
import CutterGrid

/-! Locate one candidate cut using its owner's cached component masses.
The descriptor can subsequently be recorded for three other observers
if the chosen endpoint survives as an allocated boundary. -/
namespace AzizMackenzie.FourProbe
open Target PhysicalTarget MeasureTheory
abbrev A := Fin 4
abbrev I := Fin 3
abbrev Table := FourMarks.Table
abbrev Result := Physical.Result 4

structure Probe where
  a : Point
  b : Point
  owner : A
  own : ℝ
  fill : (A → ℝ) → Result

def masses (P : Profile 4) (q : Probe) := fun j => value (P.μ j) q.a q.b
noncomputable def actual (P : Profile 4) (q : Probe) := q.fill (masses P q)
def sample (q : Probe) := q.fill (fun _ => 0)

structure Good (P : Profile 4) (i : A) (xs : Table) (t : ℝ) (q : Probe) : Prop where
  segment : q.a ≤ q.b
  known : masses P q q.owner = q.own
  constant : ∀ vs, FourMarks.pos (q.fill vs) = FourMarks.pos (sample q)
  physical : Physical.Certified (profileVal P) i xs t (actual P q)

def atStart (i : A) (xs : Table) : Probe := ⟨start,start,i,0,fun _ => ⟨[],xs,[]⟩⟩
def prepend (c : Physical.Cell 4) (q : Probe) : Probe :=
  { q with fill := fun v => let r := q.fill v; ⟨c::r.left,r.right,r.transcript⟩ }
noncomputable def point (x : ℝ) : Point := if h : x ∈ Physical.UnitCake then ⟨x,h⟩ else start
def inside (c : Physical.Cell 4) (cs : Table) (i : A) (t : ℝ) (a y : Point) : Probe :=
  ⟨a,y,i,t,fun vals => ⟨[⟨(c.ends.1,y.val),vals⟩],⟨(y.val,c.ends.2),fun j => c.cached j - vals j⟩::cs,[]⟩⟩

noncomputable def run {k} (i : A) : Table → ℝ → (Probe → Program 4 k) → Program 4 (k+1)
  | [], _, next => CutterGrid.pad (next (atStart i []))
  | c::cs, t, next =>
    if t ≤ 0 then CutterGrid.pad (next (atStart i (c::cs)))
    else if c.cached i ≤ t then run i cs (t-c.cached i) (fun q => next (prepend c q))
    else .cut i (point c.ends.1) t (fun y => next (inside c cs i t (point c.ends.1) y))

theorem boundary (P : Profile 4) (i : A) (xs : Table) (v : Physical.TableValid (profileVal P) xs) :
    Good P i xs 0 (atStart i xs) := by
  letI := P.atomless i
  refine ⟨le_rfl,?_,fun _ => rfl,?_,v,.start _,rfl,?_,by simp [actual,atStart]⟩
  · simp [masses,atStart,value,measureReal_def]
  · simp [actual,atStart,Physical.TableValid]
  · intro j; simp [actual,atStart,Physical.amount]

theorem run_ok {k} (P : Profile 4) (i : A) (xs : Table) (t : ℝ)
    (table : Physical.TableValid (profileVal P) xs) (hn : 0 ≤ t) (fits : t ≤ Physical.amount i xs)
    (next : Probe → Program 4 k) (post : ∀ q, Good P i xs t q → Verified P (next q)) :
    Verified P (run i xs t next) := by
  induction xs generalizing t next with
  | nil =>
    have e := le_antisymm fits hn
    exact CutterGrid.pad_ok P _ (post _ (by simpa only [e] using boundary P i [] table))
  | cons c cs ih =>
    have hc := table c (by simp)
    have hcs : Physical.TableValid (profileVal P) cs := fun d hd => table d (List.mem_cons_of_mem _ hd)
    by_cases hz : t ≤ 0
    · simp only [run,if_pos hz]
      exact CutterGrid.pad_ok P _ (post _ ((le_antisymm hz hn) ▸ boundary P i _ table))
    · by_cases hp : c.cached i ≤ t
      · simp only [run,if_neg hz,if_pos hp]
        have hf : t-c.cached i ≤ Physical.amount i cs := by change t ≤ c.cached i + _ at fits; linarith
        apply ih _ hcs (sub_nonneg.mpr hp) hf
        intro q g
        apply post
        refine ⟨g.segment,g.known,g.constant,?_,g.physical.rightValid,.pass c.ends g.physical.partition,?_,?_,g.physical.cost⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl|hm
          · exact hc
          · exact g.physical.leftValid _ hm
        · change c.cached i + Physical.amount i (actual P q).left = _
          rw [g.physical.target]; ring
        · intro j
          change c.cached j + Physical.amount j (actual P q).left + Physical.amount j (actual P q).right = _
          rw [add_assoc,g.physical.conserve]; rfl
      · simp only [run,if_neg hz,if_neg hp]
        let a := point c.ends.1
        let b := point c.ends.2
        have ha : a.val = c.ends.1 := by simp [a,point,hc.left]
        have hb : b.val = c.ends.2 := by simp [b,point,hc.right]
        have hab : a ≤ b := show a.val ≤ b.val by rw [ha,hb]; exact hc.order
        have hi : t < (profileVal P i).mass a.val b.val := by rw [ha,hb,←hc.values]; exact lt_of_not_ge hp
        obtain ⟨x,_,ok⟩ := P.divisible i a b hab t hn ((hi.trans_eq (profile_interval P i hab)).le)
        refine ⟨⟨_,ok⟩,?_⟩
        intro y hy
        obtain ⟨hay,hyv⟩ := (answers_iff P i a y t).mp hy
        have hyb : y.val ≤ b.val := by
          by_contra! h
          have hm := (profileVal P i).monotone b.property y.property h.le
          unfold Physical.Valuation.mass at hyv hi
          linarith
        let vals := fun j : A => value (P.μ j) a y
        have hv (j : A) : vals j = (profileVal P j).mass c.ends.1 y.val := by
          rw [←ha]; exact (profile_interval P j hy.1).symm
        have left : (⟨(c.ends.1,y.val),vals⟩ : Physical.Cell 4).Valid (profileVal P) :=
          ⟨hc.left,y.property,ha ▸ hay,hv⟩
        have right : (⟨(y.val,c.ends.2),fun j => c.cached j - vals j⟩ : Physical.Cell 4).Valid (profileVal P) := by
          refine ⟨y.property,hc.right,hb ▸ hyb,?_⟩
          intro j; change c.cached j - vals j = _
          rw [hc.values,hv]; unfold Physical.Valuation.mass; ring
        apply post
        refine ⟨hy.1,hy.2,fun _ => rfl,?_,?_,.inside _ _ _ _ (ha ▸ hay) (hb ▸ hyb),?_,?_,by simp [inside,actual]⟩
        · intro d hd; exact List.mem_singleton.mp hd ▸ left
        · intro d hd
          rcases List.mem_cons.mp hd with rfl|hm
          · exact right
          · exact hcs d hm
        · change vals i + 0 = t; exact (add_zero _).trans hy.2
        · intro j; change vals j + 0 + (c.cached j - vals j + Physical.amount j cs) = _
          change _ = c.cached j + Physical.amount j cs; ring

noncomputable def record {k} (q : Probe) (next : Result → Program 4 k) : Program 4 (k+3) :=
  if q.a=q.b then CutterGrid.pad (CutterGrid.pad (CutterGrid.pad (next (sample q))))
  else CompileTrim.readVector q.a q.b 3 q.owner.succAbove (fun v => next (q.fill (Fin.insertNth q.owner q.own v)))

theorem record_ok {k} (P : Profile 4) (q : Probe) (i : A) (xs : Table) (t : ℝ)
    (hq : Good P i xs t q) (next : Result → Program 4 k) (h : Verified P (next (actual P q))) :
    Verified P (record q next) := by
  unfold record
  split
  next e =>
    have zero : masses P q = (fun _ => 0) := by
      funext j
      letI := P.atomless j
      simp [masses,e,value,measureReal_def]
    have same : actual P q = sample q := by rw [actual,zero]; rfl
    rw [same] at h
    exact CutterGrid.pad_ok P _ (CutterGrid.pad_ok P _ (CutterGrid.pad_ok P _ h))
  next e =>
    apply CompileTrim.readVector_ok P _ _ hq.segment
    have eq : Fin.insertNth q.owner q.own (fun j => masses P q (q.owner.succAbove j)) = masses P q := by
      rw [←hq.known]; exact Fin.insertNth_self_removeNth _ _
    change Verified P (next (q.fill (Fin.insertNth q.owner q.own (fun j => masses P q (q.owner.succAbove j)))))
    rw [eq]; exact h

end AzizMackenzie.FourProbe



