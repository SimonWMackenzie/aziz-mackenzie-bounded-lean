import Selfridge

/-! Main-piece choices for Selfridge--Conway, checked against the three
concrete branches of the query tree, including tied maxima. -/
namespace AzizMackenzie.Selfridge
open Target

theorem main_choices_ok (v : Profile 3) (labels : Three Block) (pool : Block)
    (trim_exact : labels.first.mass (v.μ 1) = labels.second.mass (v.μ 1))
    (small : labels.third.mass (v.μ 1) ≤ labels.second.mass (v.μ 1))
    (equal_regular : labels.second.mass (v.μ 0) = labels.third.mass (v.μ 0))
    (trim_total : labels.first.mass (v.μ 0) + pool.mass (v.μ 0) = labels.second.mass (v.μ 0)) :
    let pick := best (labels.map (fun p => p.mass (v.μ 2)))
    let m := byRole pick.holder (mainByRole pick labels)
    (∀ i j : Fin 3, i ≠ 0 → (m j).mass (v.μ i) ≤ (m i).mass (v.μ i)) ∧
    (m pick.divider).mass (v.μ 0) = (m 0).mass (v.μ 0) ∧
    (m pick.holder).mass (v.μ 0) + pool.mass (v.μ 0) = (m 0).mass (v.μ 0) := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  dsimp only
  generalize hpick : best (labels.map (fun p => p.mass (v.μ 2))) = pick
  have top := best_spec (labels.map (fun p => p.mass (v.μ 2)))
  rw [hpick] at top
  cases pick <;> simp only [Three.map] at top
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals try
    intro i j hi
    fin_cases i <;> fin_cases j <;>
      norm_num [byRole, mainByRole, Pick.holder, Pick.divider] at * <;> grind
  all_goals simp [byRole, mainByRole, Pick.holder, Pick.divider, h10, h12, h20, h21]; linarith

end AzizMackenzie.Selfridge
