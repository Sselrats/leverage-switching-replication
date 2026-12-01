import ItoPort.NormalizedPairArea
import ItoPort.ShapeTwoIntervalKernel

/-! The exact qScale=2 identity connects the existing resonant shape-two
quadrature to the same normalized levels used by the general-F checker. -/
noncomputable section
namespace ItoPort.ShapeTwoNormalizedQuadrature
open Switching NormalizedPairArea

theorem qScale_two : qScale 2 = 2 := by
  rw [qScale_eq (by norm_num)]
  have h := Real.Gamma_nat_eq_factorial 1
  norm_num at h
  norm_num [h]

theorem bandArea_bounds (N M : ℕ) (eta i j z : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hratio : 2*b/((N:ℝ)+1) ≤ 1/2) :
    ShapeTwoIntervalKernel.areaLower N M eta i j a b (PairCost.meanReward eta i+2*z) ≤
      PairArea.bandArea 2 eta i j a b (gain 2 eta i z) ∧
    PairArea.bandArea 2 eta i j a b (gain 2 eta i z) ≤
      ShapeTwoIntervalKernel.areaUpper N M eta i j a b (PairCost.meanReward eta i+2*z) := by
  simpa only [gain, qScale_two] using
    ShapeTwoIntervalKernel.bandArea_bounds N M eta i j (PairCost.meanReward eta i+2*z) ha hab hratio
end ItoPort.ShapeTwoNormalizedQuadrature
