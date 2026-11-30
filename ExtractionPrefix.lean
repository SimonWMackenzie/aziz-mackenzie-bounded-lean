import ExtractionPassProof
import GoLeftPhysical

namespace AzizMackenzie.ExtractionMarks
open Target Physical SuffixCut Set MeasureTheory GoLeftPhysical
variable {n : ℕ}

def bundleAgents (xs : List (Bundle n)) := xs.map (fun b => b.marker.agent)

def through (i : Fin n) : List (Bundle n) → Set ℝ
  | [] => ∅
  | s::xs => if s.marker.agent = i then area s.table else area s.table ∪ through i xs

def atIndex (xs : List (Bundle n)) (k : ℕ) : Set ℝ :=
  ((xs[k]?).map (fun b => area b.table)).getD ∅

theorem prefix_cons (s : Bundle n) (xs : List (Bundle n)) (k : ℕ) :
    stripPrefix (atIndex (s::xs)) (k+1) = area s.table ∪ stripPrefix (atIndex xs) k := by
  induction k with
  | zero => simp [stripPrefix,atIndex]
  | succ k ih =>
    rw [stripPrefix,ih,stripPrefix,Set.union_assoc]
    rfl

theorem lookup_prefix (i : Fin n) (xs : List (Bundle n)) (mem : i ∈ bundleAgents xs) :
    stripPrefix (atIndex xs) ((bundleAgents xs).idxOf i + 1) = through i xs := by
  induction xs with
  | nil => simp [bundleAgents] at mem
  | cons s xs ih =>
    by_cases eq : s.marker.agent = i
    · simp [bundleAgents,through,eq,stripPrefix,atIndex]
    · have inTail : i ∈ bundleAgents xs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      change stripPrefix (atIndex (s::xs)) ((s.marker.agent :: bundleAgents xs).idxOf i + 1) = _
      rw [List.idxOf_cons_ne _ eq,prefix_cons,through,if_neg eq,ih inTail]

theorem Carved.names_eq {p : Profile n} {R} {lo ms bs last}
    (built : Carved p R lo ms bs last) : bundleAgents bs = ms.map Mark.agent := by
  induction built with
  | nil => rfl
  | cons _ _ _ _ ih => exact congrArg (_ :: ·) ih

theorem Carved.prefix_geometry {p : Profile n} {R} {lo ms bs last}
    (built : Carved p R lo ms bs last) (i : Fin n) (mem : i ∈ bundleAgents bs)
    (starts : ∀ m ∈ ms, lo ≤ m.endpoint)
    (order : ms.Pairwise (fun a b => a.endpoint ≤ b.endpoint)) :
    ∃ m ∈ ms, m.agent = i ∧ through i bs = R ∩ Ioc lo m.endpoint := by
  induction built with
  | nil => simp [bundleAgents] at mem
  | @cons lo m ms xs bs tail valid ord geom more ih =>
    by_cases eq : m.agent = i
    · exact ⟨m,List.mem_cons_self,eq,by simpa [through,eq] using geom⟩
    · have hm : i ∈ bundleAgents bs := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      have mo := List.pairwise_cons.mp order
      obtain ⟨t,ht,who,shape⟩ := ih hm mo.1 mo.2
      refine ⟨t,List.mem_cons_of_mem _ ht,who,?_⟩
      simp only [through,eq,if_false,geom,shape]
      rw [←Set.inter_union_distrib_left,Set.Ioc_union_Ioc_eq_Ioc (starts m List.mem_cons_self) (mo.1 t ht)]

theorem Issued.marks_paid {p : Profile n} {f : ℝ} {j : Job n} {xs ms bs tail}
    (h : Issued p f j xs ms bs tail) (v : TableValid (PhysicalTarget.profileVal p) xs)
    (i : Fin n) (member : i ∈ bundleAgents bs) :
    (p.μ i).real (stripPrefix (atIndex bs) ((bundleAgents bs).idxOf i + 1)) = j.bonus i := by
  rw [lookup_prefix i bs member]
  obtain ⟨m,hm,who,geo⟩ := h.tables.prefix_geometry i member h.nonneg h.sorted
  have eq : area xs ∩ Ioc 0 m.endpoint = area xs ∩ Iic m.endpoint := by
    ext z
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,area_pos v a.1,a.2⟩⟩
  rw [geo,eq]
  have vals := (h.reports m hm).2.1 i
  have own := (h.reports m hm).1
  rw [who] at own
  exact vals.symm.trans own

end AzizMackenzie.ExtractionMarks

