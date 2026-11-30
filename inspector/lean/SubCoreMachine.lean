import ContestQuery
import LiveMarks

/-! The SubCore control flow on actual suffix record identifiers. Each request
for a marking pass is implemented by the physical Cut/Evaluate decision tree
in `ContestQuery`. The machine uses the ordered root label and agent sets to
resolve all discretionary choices. A copied benchmark carries its old
dimension so that later comparisons append exactly the intervening zeros. -/
namespace AzizMackenzie.SubCoreMachine

open Records Target
abbrev Id (n : ℕ) := Fin n
abbrev Book (n : ℕ) := Records.ContestBatch.Book (Id n) (Id n)
abbrev Log (n : ℕ) := List (Records.ContestBatch.Entry (Id n) (Id n))

structure World (n : ℕ) where
  d : ℕ
  records : State (Id n) (Id n) d

structure Scalar where
  d : ℕ
  value : Value d

def zeroValue : (d : ℕ) → Value d
  | 0 => toLex (0, (0 : ℚ))
  | d+1 => liftValue (zeroValue d) 0

def Scalar.read (b : Scalar) : (d : ℕ) → Value d
  | 0 => if h : b.d = 0 then cast (congrArg Value h) b.value else zeroValue 0
  | d+1 => if h : b.d = d+1 then cast (congrArg Value h) b.value
    else liftValue (b.read d) 0

@[simp] theorem Scalar.read_birth (b : Scalar) : b.read b.d = b.value := by
  cases b with
  | mk d v => cases d <;> simp [Scalar.read]

theorem Scalar.read_succ (b : Scalar) {d : ℕ} (h : b.d ≤ d) :
    b.read (d+1) = liftValue (b.read d) 0 := by
  rw [Scalar.read, dif_neg (by omega)]

structure Hand (n : ℕ) where
  agent : Id n
  label : Id n
  record : ℕ
  deriving DecidableEq

structure Call (n : ℕ) where
  agents : List (Id n)
  labels : List (Id n)
  margin : Id n → ℕ
  benchmark : Id n → Scalar

structure Reply (n : ℕ) where
  world : World n
  hands : List (Hand n)

variable {n : ℕ}

def hasAgent (xs : List (Hand n)) (a : Id n) : Bool := xs.any (·.agent == a)
def occupied (xs : List (Hand n)) (k : Id n) : Bool := xs.any (·.label == k)

noncomputable def owners (w : World n) (xs : List (Hand n)) : World n :=
  ⟨w.d+1, w.records.own (fun i => hasAgent xs i = true)
    (fun r => (xs.find? (·.record == r)).map Hand.agent)⟩

/-- Fixed list order wins equalities. -/
noncomputable def favorite (w : World n) (i : Id n) (margin : Id n → ℕ) :
    List (Id n) → Option (Id n)
  | [] => none
  | k::ks =>
    match favorite w i margin ks with
    | none => some k
    | some l =>
      if w.records.score i (margin k) < w.records.score i (margin l) then some l else some k

/-- Scan the current chain from the right, ignoring marks by retired winners.
The original marking log stores stable record identifiers, so adding new
records in recursive calls does not change which old marks can be found. -/
def lookupMark (log : Log n) (won : List (Hand n)) (k : Id n) (r : ℕ) :
    Option (Hand n) :=
  (log.find? (fun e => e.pair.2 == k && e.record == some r && !hasAgent won e.pair.1)).map
    (fun e => ⟨e.pair.1,k,r⟩)

def rightmost (w : World n) (log : Log n) (won : List (Hand n)) (k : Id n) :
    Option (Hand n) := (w.records.chain k).reverse.findSome? (lookupMark log won k)

def initialWinners (w : World n) (log : Log n) (players labels : List (Id n)) :
    List (Hand n) :=
  let wins := labels.filterMap (rightmost w log [])
  players.filterMap fun i => wins.find? (·.agent == i)

def childCall (w : World n) (f : Call n) (players labels : List (Id n)) (log : Log n)
    (won : List (Hand n)) : Call n where
  agents := players.filter (hasAgent won)
  labels := labels
  margin k := ((rightmost w log won k).map Hand.record).getD (f.margin k)
  benchmark i := match won.find? (·.agent == i) with
    | some x => ⟨w.d,w.records.score i x.record⟩
    | none => ⟨0,zeroValue 0⟩

inductive Failure
  | noFavorite | noUncontested | noOutsider | noFreeLabel | noFreeMark | badSize
  deriving DecidableEq

/-- Pure steps are carried out locally; the sole oracle instruction denotes
one marking pass over an explicitly enumerated set of agent/label pairs. -/
inductive Script (n : ℕ) (R : Type) where
  | ok (r : R)
  | fail (reason : Failure)
  | mark (margin : Id n → ℕ) (players labels : List (Id n)) (start : Book n)
      (next : Book n → Script n R)

def Script.bind {R S : Type} (t : Script n R) (k : R → Script n S) : Script n S :=
  match t with
  | .ok v => k v
  | .fail r => .fail r
  | .mark m a l w next => .mark m a l w fun out => (next out).bind k

abbrev Run (n : ℕ) := World n → Call n → Script n (Reply n)

/-- Each call's current winner set grows by one after a successful admission.
The final nested call includes the last winner admitted by the loop. -/
noncomputable def returns (child : Run n) (f : Call n)
    (players labels free : List (Id n)) (log : Log n) :
    ℕ → World n → List (Hand n) → Script n (Reply n)
  | 0, _, _ => .fail .badSize
  | fuel+1, w, won =>
    let request := childCall w f players labels log won
    (child (owners w won) request).bind fun y =>
      if won.length = labels.length then
        match players.find? (fun i => !hasAgent won i) with
        | none => .fail .noOutsider
        | some i =>
          match favorite y.world i f.margin free with
          | none => .fail .noUncontested
          | some k => .ok ⟨y.world,⟨i,k,f.margin k⟩::y.hands⟩
      else
        match labels.find? (fun k => !occupied y.hands k) with
        | none => .fail .noFreeLabel
        | some k =>
          match rightmost y.world log won k with
          | none => .fail .noFreeMark
          | some head => returns child f players labels free log fuel y.world (head::y.hands)

/-- Insert the next agent into the actual preceding tentative allocation. -/
noncomputable def stage (child : Run n) (launch : World n) (f : Call n)
    (w : World n) (hands : List (Hand n)) (i : Id n) : Script n (Reply n) :=
  match favorite launch i f.margin f.labels with
  | none => .fail .noFavorite
  | some k =>
    if !occupied hands k then .ok ⟨w,⟨i,k,f.margin k⟩::hands⟩ else
      let players := f.agents.filter (fun a => a == i || hasAgent hands a)
      let labels := f.labels.filter (occupied hands)
      let free := f.labels.filter (fun l => !occupied hands l)
      let marked := owners w hands
      let target := fun a =>
        let b := (f.benchmark a).read marked.d
        match favorite marked a f.margin free with
        | none => b
        | some l => max b (marked.records.score a (f.margin l))
      .mark f.margin players labels ⟨marked.d,marked.records,target,[]⟩ fun z =>
        let v : World n := ⟨z.d,z.state⟩
        returns child f players labels free z.log (labels.length+1) v
          (initialWinners v z.log players labels)

noncomputable def stages (child : Run n) (launch : World n) (f : Call n) :
    List (Id n) → Reply n → Script n (Reply n)
  | [], y => .ok y
  | i::is, y => (stage child launch f y.world y.hands i).bind (stages child launch f is)

noncomputable def run : ℕ → Run n
  | 0 => fun _ _ => .fail .badSize
  | d+1 => fun w f => stages (run d) w f f.agents ⟨w,[]⟩

end AzizMackenzie.SubCoreMachine
