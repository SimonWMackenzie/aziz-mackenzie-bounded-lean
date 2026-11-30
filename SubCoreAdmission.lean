import SubCoreRound

/-! Outsider marks remain binding during recursive winner calls. The
outsider admitted at a free margin and every already assigned winner
form an actual envy-free matching for the next signed refinement. -/
namespace AzizMackenzie.SubCoreMachine
open Records Records.ContestBatch
variable {n : ℕ}

def LiveFor (w : World n) (f : Call n) (log : Log n) (i : Id n) (threshold : Scalar) : Prop :=
  ∀ e ∈ log, e.pair.1 = i →
    match e.record with
    | none => w.records.score i (f.margin e.pair.2) < threshold.read w.d
    | some r => r ∈ w.records.chain e.pair.2 ∧ w.records.score i r = threshold.read w.d

theorem live_at_placement {z : Book n} {phys last} (f : Call n) (s : Sound z f.margin last phys)
    (i : Id n) : LiveFor (bookWorld z) f z.log i ⟨z.d,z.target i⟩ := by
  intro e he same
  have q := s.live e he
  have born (a : Id n) : (⟨z.d,z.target a⟩ : Scalar).read z.d = z.target a := Scalar.read_birth _
  rw [←same]
  cases hit : e.record <;> simpa [Satisfied,hit,bookWorld,born] using q

theorem LiveFor.grow {w y : World n} {f log i threshold} (h : LiveFor w f log i threshold)
    {T} (changes : Changes T w y) (notActive : ∀ k, ¬T i k)
    (dims : threshold.d ≤ w.d) (named : ∀ k, f.margin k ∈ w.records.chain k) :
    LiveFor y f log i threshold := by
  intro e he same
  have obs := h e he same
  cases hit : e.record with
  | none =>
    rw [hit] at obs
    exact changes.strict (.entry i e.pair.2 (f.margin e.pair.2)) (.scalar threshold)
      (named _) dims obs
  | some r =>
    rw [hit] at obs
    exact ⟨changes.names _ _ obs.1,changes.frozen (.entry i e.pair.2 r) (.scalar threshold)
      obs.1 dims (notActive _) trivial obs.2⟩

theorem outsider_cap {w : World n} {phys} (v : Valid w.records phys)
    {f : Call n} {old log} (round : Round w f old log) (won : List (Hand n)) {i : Id n}
    (outsider : hasAgent won i = false) (k : Id n) {b : Scalar} (live : LiveFor w f log i b)
    (attempted : ∃ e ∈ log, e.pair = (i,k)) :
    w.records.score i (((rightmost w log won k).map Hand.record).getD (f.margin k)) ≤ b.read w.d := by
  obtain ⟨e,he,pair⟩ := attempted
  have observed := live e he (congrArg Prod.fst pair)
  cases hit : e.record with
  | none =>
    rw [hit,pair] at observed
    cases ans : rightmost w log won k with
    | none => exact observed.le
    | some h =>
      obtain ⟨_,_,_,⟨d,hd,stamp,actual⟩,_⟩ := scan_facts v ans
      have within := (round.inLog d hd _ actual).2 i
      rw [stamp] at within
      exact within.trans observed.le
  | some r =>
    rw [hit,pair] at observed
    have eligible : Eligible log won k r :=
      ⟨e,he,congrArg Prod.snd pair,hit,by simpa [pair] using outsider⟩
    have ex := scan_present.mpr ⟨r,observed.1,eligible⟩
    cases ans : rightmost w log won k with
    | none => rw [ans] at ex; cases ex
    | some h => exact ((scan_facts v ans).2.2.2.2 r observed.1 eligible i).trans_eq observed.2

theorem at_outsider_mark {w : World n} {phys} (v : Valid w.records phys) {f log won k h}
    (atMark : rightmost w log won k = some h) {b : Scalar} (live : LiveFor w f log h.agent b) :
    h.label = k ∧ h.record ∈ w.records.chain k ∧ hasAgent won h.agent = false ∧
    w.records.score h.agent h.record = b.read w.d := by
  obtain ⟨label,name,outsider,⟨e,he,pair,mark⟩,_⟩ := scan_facts v atMark
  have eq := live e he (congrArg Prod.fst pair)
  rw [mark] at eq
  exact ⟨label,name,outsider,eq.2⟩

theorem admission_of_return {w : World n} {v} {touch} (start : Valid w.records v)
    (f : Call n) (old won : List (Hand n)) (players labels : List (Id n)) (log : Log n)
    (y : Reply n) (grow : Changes touch w y.world) (current : Valid y.world.records v)
    (initial : Round w f old log)
    (inputs : ∀ k, k ∈ labels ↔ ∃ x ∈ old, x.label = k)
    (who : ∀ i, hasAgent won i = true ↔ ∃ x ∈ y.hands, x.agent = i)
    (returned : Good y.world (childCall w f players labels log won) y.hands)
    (attempted : log.map Entry.pair = (players.product labels).reverse)
    (target : Id n → Scalar)
    (truth : ∀ i, hasAgent won i = false → LiveFor y.world f log i (target i))
    (positive : ∀ i, (zeroValue y.world.d) < (target i).read y.world.d)
    (k : Id n) (allowed : k ∈ labels) (free : occupied y.hands k = false) :
    ∃ h, rightmost y.world log won k = some h ∧ hasAgent won h.agent = false ∧
      Good y.world (childCall w f players labels log won) (h::y.hands) := by
  let child := childCall w f players labels log won
  have r := initial.grow start grow
  have known (l rid) (el : Eligible log won l rid) : rid ∈ w.records.chain l := by
    obtain ⟨e,he,lab,stamp,_⟩ := el
    exact lab ▸ (initial.inLog e he rid stamp).1
  have starts (l) : child.margin l = ((rightmost y.world log won l).map Hand.record).getD (f.margin l) :=
    by rw [scan_unchanged start current grow log won l (known l)]; rfl
  obtain ⟨h,made⟩ := free_admission current f child old won y.hands log r returned inputs who
    starts k allowed free
  have notWon := (scan_facts current made).2.2.1
  obtain ⟨label,name,_,equal⟩ := at_outsider_mark current made (truth _ notWon)
  have actual : child.margin k = h.record := by simp [starts,made]
  have logged := (scan_facts current made).2.2.2.1
  obtain ⟨e,he,pair,_⟩ := logged
  have inCrew : h.agent ∈ players := by
    have yes : e.pair ∈ log.map Entry.pair := List.mem_map_of_mem he
    rw [attempted,List.mem_reverse,pair] at yes
    exact (List.mem_product.mp yes).1
  have notPresent : h.agent ∉ y.hands.map Hand.agent := by
    rintro hmem
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hmem
    have yes := (who _).mpr ⟨q,hq,eq⟩
    simp [notWon] at yes
  have optional : won.find? (·.agent == h.agent) = none := by
    apply List.find?_eq_none.mpr
    intro q hq eq
    have yes : hasAgent won h.agent = true := List.any_eq_true.mpr ⟨q,hq,eq⟩
    simp [notWon] at yes
  have zero : (child.benchmark h.agent).read y.world.d = zeroValue y.world.d := by
    simp only [child,childCall,optional]
    have allZero (d : ℕ) : (⟨0,zeroValue 0⟩ : Scalar).read d = zeroValue d := by
      induction d with
      | zero => rfl
      | succ d ih => rw [Scalar.read_succ _ (Nat.zero_le _),ih]; rfl
    exact allZero _
  have best (l : Id n) (hl : l ∈ child.labels) :
      y.world.records.score h.agent (child.margin l) ≤ y.world.records.score h.agent (child.margin k) := by
    have tried : (h.agent,l) ∈ log.map Entry.pair := by
      rw [attempted,List.mem_reverse]
      exact List.mem_product.mpr ⟨inCrew,hl⟩
    rw [starts l,actual,equal]
    exact outsider_cap current r won notWon l (truth _ notWon) (List.mem_map.mp tried)
  obtain ⟨a,l,rid⟩ := h
  dsimp only at label actual equal notWon notPresent
  subst l
  subst rid
  exact ⟨_,made,notWon,add_free returned notPresent free allowed name
    (zero.trans_le ((positive _).le.trans_eq equal.symm)) best⟩

end AzizMackenzie.SubCoreMachine
