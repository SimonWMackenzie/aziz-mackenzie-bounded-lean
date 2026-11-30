import MainBranchProof

namespace AzizMackenzie.MainSchedule
open Target Physical Main ResidueLift ExtractionMarks MeasuredExits Set MeasureTheory

structure AfterGoLeft (n : ℕ) where
  paid : Allocation n
  remaining : Table n
  group : Finset (Fin n)

def AfterGoLeft.bank {n} (out : AfterGoLeft n) := ⋃ i, holdings out.paid i

structure AfterGoLeftOK {n} (v : Profile n) (W : Set ℝ) (R : Table n) (f : ℝ) (out : AfterGoLeft n) : Prop where
  rest : MeasuredExits.Checked v out.remaining
  division : Division out.bank (holdings out.paid)
  fair : EnvyFree v.μ (holdings out.paid)
  apart : Disjoint out.bank (area out.remaining)
  cover : out.bank ∪ area out.remaining = W
  nonempty : 0<out.group.card
  proper : out.group.card<n
  shrunk : ∀ i, amount i out.remaining ≤ amount i R
  margin : ∀ i, i∉out.group → ∀ j∈out.group,
    (v.μ i).real (holdings out.paid j) + f^2 * amount i R ≤ (v.μ i).real (holdings out.paid i)

structure SuccessHandler (n N cost : ℕ) where
  run : {b : ℕ} → Bases N n → Frame n → List (AssignedStrips n) → Table n →
    (AfterGoLeft n → Program n b) → Program n (b+cost)

/-- The GoLeft caller supplies the original Core trace and the archive of
every permanent award accumulated since then, as well as the extraction trace. -/
def SuccessHandler.Correct {n N cost} (B : ℕ) (hn : 0<n) (go : SuccessHandler n N cost) : Prop :=
  ∀ {b} (v : Profile n) (input : Table n) (_chk : MeasuredExits.Checked v input)
    (base : Bases N n) (sealed : State n) (x : Frame n) (fs : List (AssignedStrips n)) (tail : Table n),
    Generated v hn 0 (start input) N base sealed → Good v (area input) sealed →
    Good v (area input) x.toState → Archive v sealed x →
    (∀ i, 0<amount i x.remaining) →
    (∀ j ∈ familyJobs base, Clear (fraction n B) (fun i => amount i x.remaining) j) →
    PassPath v (fraction n B) (familyJobs base) [] x.remaining (.success fs tail) →
    ∀ (next : AfterGoLeft n → Program n b),
      (∀ out, AfterGoLeftOK v (area input) x.remaining (fraction n B) out → Verified v (next out)) →
      Verified v (go.run base x fs tail next)

end AzizMackenzie.MainSchedule