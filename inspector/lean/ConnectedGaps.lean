import ConnectedCuts
namespace AzizMackenzie.ConnectedCuts
open Target Physical PhysicalTarget SuffixCut IntervalLists ExtractionMarks Set
variable {n : ℕ}

/-- Sort the held intervals first. The complement then consists of the gaps
before, between and after them. Empty endpoint gaps can stay in the list. -/
def gaps (right : Point) : Point → List (Point × Point) → List (Point × Point)
  | left,[] => [(left,right)]
  | left,(a,b)::held => (left,a)::gaps right b held

def half (q : Point × Point) : Set ℝ := Ioc q.1.val q.2.val

def track (right : Point) : Point → List (Point × Point) → Prop
  | left,[] => left ≤ right
  | left,(a,b)::held => left ≤ a ∧ a ≤ b ∧ track right b held

theorem gapCount (right left : Point) (hs : List (Point × Point)) :
    (gaps right left hs).length = hs.length+1 := by
  induction hs generalizing left with
  | nil => rfl
  | cons h hs ih => simp [gaps,ih]

theorem endpoints {right left : Point} {hs : List (Point × Point)} (ok : track right left hs) :
    left ≤ right ∧ ∀ g ∈ gaps right left hs, left ≤ g.1 ∧ g.1 ≤ g.2 ∧ g.2 ≤ right := by
  induction hs generalizing left with
  | nil =>
    refine ⟨ok,?_⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨le_rfl,ok,le_rfl⟩
  | cons h hs ih =>
    obtain ⟨before,ord,tail⟩ := ok
    obtain ⟨br,inside⟩ := ih tail
    refine ⟨before.trans (ord.trans br),?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl|member
    · exact ⟨le_rfl,before,ord.trans br⟩
    · obtain ⟨lo,sort,hi⟩ := inside g member
      exact ⟨before.trans (ord.trans lo),sort,hi⟩

theorem splitSupport {right left : Point} {hs : List (Point × Point)} (ok : track right left hs)
    (x : ℝ) : x ∈ Ioc left.val right.val ↔
      (∃ g ∈ gaps right left hs, x ∈ half g) ∨ ∃ h ∈ hs, x ∈ half h := by
  induction hs generalizing left with
  | nil => simp [gaps,half]
  | cons h hs ih =>
    obtain ⟨start,ord,tail⟩ := ok
    obtain ⟨a,b⟩ := h
    have last := (endpoints tail).1
    constructor
    · intro hx
      by_cases aCut : x ≤ a.val
      · exact Or.inl ⟨_,List.mem_cons_self,hx.1,aCut⟩
      · by_cases bCut : x ≤ b.val
        · exact Or.inr ⟨_,List.mem_cons_self,lt_of_not_ge aCut,bCut⟩
        · rcases (ih tail).mp ⟨lt_of_not_ge bCut,hx.2⟩ with ⟨g,hg,hz⟩|⟨c,hc,hz⟩
          · exact Or.inl ⟨g,List.mem_cons_of_mem _ hg,hz⟩
          · exact Or.inr ⟨c,List.mem_cons_of_mem _ hc,hz⟩
    · rintro (⟨g,hg,hz⟩|⟨c,hc,hz⟩)
      · rcases List.mem_cons.mp hg with rfl|hg
        · exact ⟨hz.1,hz.2.trans (show a.val ≤ right.val from ord.trans last)⟩
        · have inner := (ih tail).mpr (Or.inl ⟨g,hg,hz⟩)
          exact ⟨(show left.val ≤ b.val from start.trans ord).trans_lt inner.1,inner.2⟩
      · rcases List.mem_cons.mp hc with rfl|hc
        · exact ⟨(show left.val ≤ a.val from start).trans_lt hz.1,hz.2.trans last⟩
        · have inner := (ih tail).mpr (Or.inr ⟨c,hc,hz⟩)
          exact ⟨(show left.val ≤ b.val from start.trans ord).trans_lt inner.1,inner.2⟩

/-- The measured real mass decomposes without any monotonicity assumption
beyond the one already required of a cake valuation. -/
theorem gap_mass (v : Physical.Valuation) (right left : Point) (hs : List (Point × Point)) :
    v.mass left right =
      ((gaps right left hs).map (fun e => v.mass e.1 e.2)).sum + (hs.map (fun e => v.mass e.1 e.2)).sum := by
  induction hs generalizing left with
  | nil => simp [gaps]
  | cons h hs ih =>
    obtain ⟨a,b⟩ := h
    have later := ih b
    simp only [gaps,List.map_cons,List.sum_cons]
    unfold Valuation.mass at *
    linarith

end AzizMackenzie.ConnectedCuts


