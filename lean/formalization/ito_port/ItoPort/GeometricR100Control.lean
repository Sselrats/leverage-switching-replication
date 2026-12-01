import ItoPort.GeometricR100Numerics
import ItoPort.ActualSubmenuIndispensable

/-!
# Actual R=100 indispensability at the printed cost

For the finite menu {1,101,10001,1000001}, F=2 and eta=1, cost 21/20
makes the full actual CIR control problem active and every proper nonempty
submenu inactive. The original anchor can be deleted, and all prescribed
initial labels are allowed. Singleton inactivity is discharged by the actual
no-intervention theorem, through `submenu_value_eq_holding`.
-/

noncomputable section
namespace ItoPort.GeometricR100Control
open Switching MeasureTheory ProbabilityTheory Set CIRSwitchingControl
open ActualSubmenuIndispensable
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

/-- Full-menu activity follows from the independently certified actual costs. -/
theorem full_active (j : Fin 4) :
    (1 / 2 : EReal) < fullValue hBF hcont hnull 2 x (by norm_num) hx
      1 100 (21 / 20) (by norm_num) 3 j := by
  have h := full_value_gt_anchor hBF hcont hnull 2 x (by norm_num) hx
    (eta := 1) (R := 100) (cost := 21 / 20) (N := 3)
    (by norm_num) (by norm_num) (by norm_num) GeometricR100Numerics.separating_cost.1 j
  norm_num [PairCost.meanReward] at h
  exact h

/-- Every proper submenu is inactive at its own least retained level, from any initial label. -/
theorem proper_inactive (M : Finset ℕ) (hM : M.Nonempty)
    (hproper : M ⊂ Finset.range 4) (i : M) :
    submenuValue hBF hcont hnull 2 x (by norm_num) hx
        1 100 (21 / 20) (by norm_num) M i =
      (PairCost.meanReward 1 (GeometricMenu.level 1 100 (M.min' hM)) : EReal) := by
  have hcard : M.card = (M.card - 1) + 1 := by have := Finset.card_pos.mpr hM; omega
  have ht := (GeometricR100Numerics.separating_cost.2 M hproper).le
  rw [submenu_value_eq_holding hBF hcont hnull 2 x (by norm_num) hx
    (eta := 1) (R := 100) (cost := 21 / 20) (N := 3)
    (by norm_num) (by norm_num) (by norm_num) M hcard hproper.1 ht i,
    SubmenuReindex.level_zero_eq_min]

/-- Literal finite-R realization: all nonempty proper subsets, including those
without the original anchor, are strictly worse than the full menu. -/
theorem all_proper_inactive_and_strict_gap (M : Finset ℕ) (hM : M.Nonempty)
    (hproper : M ⊂ Finset.range 4) (i : M) :
    submenuValue hBF hcont hnull 2 x (by norm_num) hx
        1 100 (21 / 20) (by norm_num) M i =
      (PairCost.meanReward 1 (GeometricMenu.level 1 100 (M.min' hM)) : EReal) ∧
    ∀ j : Fin 4, submenuValue hBF hcont hnull 2 x (by norm_num) hx
      1 100 (21 / 20) (by norm_num) M i <
      fullValue hBF hcont hnull 2 x (by norm_num) hx
        1 100 (21 / 20) (by norm_num) 3 j := by
  refine ⟨proper_inactive hBF hcont hnull x hx M hM hproper i, ?_⟩
  intro j
  have ht := (GeometricR100Numerics.separating_cost.2 M hproper).le
  have hle := submenu_value_le_anchor hBF hcont hnull 2 x (by norm_num) hx
    (eta := 1) (R := 100) (cost := 21 / 20) (N := 3)
    (by norm_num) (by norm_num) (by norm_num) M hproper.1 ht i
  norm_num [PairCost.meanReward] at hle
  exact hle.trans_lt (full_active hBF hcont hnull x hx j)

end ItoPort.GeometricR100Control
