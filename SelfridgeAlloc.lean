import Selfridge
import SelfridgeGeometry

namespace AzizMackenzie.Selfridge
open Set MeasureTheory Target

/-- The labels after trimming are partitioned by the actual main-piece
assignment in every branch of the first chooser's decision. -/
theorem mainTrimDiv {C : Set ℝ} (q : Three Block) (pick : Pick) (x : Point)
    (hp : Main.Division C (fun i => (q.atIdx i).pts))
    (ha : q.first.a ≤ x) (hb : x ≤ q.first.b) :
    let labels : Three Block := ⟨q.first.left x, q.second, q.third⟩
    let r := q.first.right x
    Main.Division (C \ r.pts) (fun i => (byRole pick.holder (mainByRole pick labels) i).pts) ∧
      Disjoint (C \ r.pts) r.pts ∧ (C \ r.pts) ∪ r.pts = C := by
  let labels : Three Block := ⟨q.first.left x, q.second, q.third⟩
  obtain ⟨hdiv,hdis,hcov⟩ := trim_division q.atIdx 0 x hp ha hb
  refine ⟨?_,hdis,hcov⟩
  have hlabels : Main.Division (C \ (q.first.right x).pts) (fun i => (labels.atIdx i).pts) := by
    convert hdiv using 1
    funext i
    fin_cases i <;> rfl
  let ord := match pick with
    | .first => OrderThree.cba
    | .second => OrderThree.cab
    | .third => OrderThree.bac
  have ho := order_division labels ord hlabels
  convert ho using 1
  funext i
  cases pick <;> fin_cases i <;> rfl

end AzizMackenzie.Selfridge
