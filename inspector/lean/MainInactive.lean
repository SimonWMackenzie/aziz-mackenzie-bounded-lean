import MainPermanent
import MainBaseBook
import MainGoLeftAPI

namespace AzizMackenzie.MainSchedule
open Target Physical MeasuredExits ExtractionMarks Set MeasureTheory ResidueLift Main

noncomputable def parked {N n} (base : Bases N n) (x : Frame n) (work : Finset (Fin N)) :=
  join x.permanent (book base (outside work))

def activeRegion {N n} (base : Bases N n) (x : Frame n) (work : Finset (Fin N)) :=
  area x.remaining ∪ ⋃ j ∈ work, rowArea base j

def parkedArea {N n} (base : Bases N n) (x : Frame n) (work : Finset (Fin N)) :=
  permanentBank x ∪ span base (outside work)

structure ParkedOK {n N} (v : Profile n) (W : Set ℝ) (base : Bases N n) (x : Frame n)
    (work : Finset (Fin N)) : Prop where
  division : Division (parkedArea base x work) (holdings (parked base x work))
  fair : EnvyFree v.μ (holdings (parked base x work))
  apart : Disjoint (parkedArea base x work) (activeRegion base x work)
  cover : parkedArea base x work ∪ activeRegion base x work = W

theorem parked_ok {n N} {v : Profile n} {pos : 0<n} (input : Table n) (base : Bases N n)
    (sealed : State n) (x : Frame n) (work : Finset (Fin N))
    (gen : Generated v pos 0 (start input) N base sealed) (initial : Good v (area input) sealed)
    (archive : Archive v sealed x) (now : Good v (area input) x.toState) :
    ParkedOK v (area input) base x work := by
  have facts := archive_facts gen initial archive now
  have saved := archive.permanent_ok
  have outsidePart := BaseFacts.book_ok facts (outside work) ((List.nodup_finRange N).filter _)
  have allPart := BaseFacts.book_ok facts (List.finRange N) (List.nodup_finRange N)
  have cak : sealed.cake = book base (List.finRange N) := by
    funext i
    simpa only [start,List.nil_append,flattenBases,book] using gen.awards i
  have sealedArea : bank sealed = span base (List.finRange N) := by
    change (⋃ i, holdings sealed.cake i) = _
    rw [cak,allPart.1.covers]
  have fullSplit : bank sealed = span base (outside work) ∪ span base (kept work) :=
    sealedArea.trans (span_univ base work)
  have keepArea : (⋃ j ∈ work, rowArea base j) = span base (kept work) := by simp [span]
  have outer := saved.apart
  rw [fullSplit,disjoint_union_left] at outer
  have ap : Disjoint (permanentBank x) (span base (outside work)) := outer.1.symm
  obtain ⟨d,ef⟩ := join_fair v _ _ saved.division outsidePart.1 ap saved.envy outsidePart.2
  have partition : bank x.toState = bank sealed ∪ permanentBank x := by
    ext z
    simp only [bank,permanentBank,holdings,mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,inside⟩
      rw [archive.breakdown i,cells_append] at inside
      exact inside.elim (fun h => Or.inl ⟨_,h⟩) (fun h => Or.inr ⟨_,h⟩)
    · rintro (⟨i,mem⟩|⟨i,mem⟩)
      · exact ⟨i,by rw [archive.breakdown i,cells_append]; exact Or.inl mem⟩
      · exact ⟨i,by rw [archive.breakdown i,cells_append]; exact Or.inr mem⟩
  have old := now.apart
  rw [partition,fullSplit,disjoint_union_left,disjoint_union_left] at old
  have cross := BaseFacts.span_disjoint facts (ids:=outside work) (others:=kept work)
    (by intro j out mem; exact ((mem_outside _ _).mp out) ((mem_kept _ _).mp mem))
  refine ⟨d,ef,?_,?_⟩
  · unfold parkedArea activeRegion; rw [keepArea]
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨old.2,outer.2.symm⟩,
      disjoint_union_right.mpr ⟨old.1.1,cross⟩⟩
  · unfold parkedArea activeRegion; rw [keepArea,←now.cover,partition,fullSplit]
    ac_rfl

/-- After GoLeft has divided its active region, restore the permanent and
inactive awards to their original owners. Their own envy-free inequalities
preserve the terminal cross-group margin. -/
noncomputable def addParked {n N} (base : Bases N n) (x : Frame n) (work : Finset (Fin N))
    (a : AfterGoLeft n) : AfterGoLeft n := { a with paid := join (parked base x work) a.paid }

theorem addParked_ok {n N} (v : Profile n) {W base x work}
    (h : ParkedOK (n:=n) (N:=N) v W base x work) {f out}
    (active : AfterGoLeftOK v (activeRegion base x work) x.remaining f out) :
    AfterGoLeftOK v W x.remaining f (addParked base x work out) := by
  letI (i : Fin n) := v.finite i
  have clear := h.apart
  rw [←active.cover,disjoint_union_right] at clear
  obtain ⟨d,ef⟩ := join_fair v _ _ h.division active.division clear.1 h.fair active.fair
  have paid : (addParked base x work out).bank = parkedArea base x work ∪ out.bank := d.covers
  refine ⟨active.rest,paid.symm ▸ d,ef,?_,?_,active.nonempty,active.proper,active.shrunk,?_⟩
  · rw [paid]; exact disjoint_union_left.mpr ⟨clear.2,active.apart⟩
  · rw [paid]; change (parkedArea base x work ∪ out.bank) ∪ area out.remaining = W
    rw [union_assoc,active.cover,h.cover]
  · intro i no j mem
    change (v.μ i).real (holdings (join _ _) j) + _ ≤ (v.μ i).real (holdings (join _ _) i)
    rw [holdings_join,combine_value v.μ h.division active.division clear.1,
      combine_value v.μ h.division active.division clear.1]
    linarith [active.margin i no j mem,h.fair i j]

end AzizMackenzie.MainSchedule