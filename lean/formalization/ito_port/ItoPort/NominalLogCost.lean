import ItoPort.ShapeTwoIntervalKernel

/-!
# The exact physical log cost in the nominal CIR example

The wealth loss is 18 basis points, so the normalized running-time cost is
`-(kappa/theta)*log(1-c)`, not the linear approximation `(kappa/theta)*c`.
The enclosure below is proved from a finite logarithm series with its proved
remainder. It does not certify any policy value by itself.
-/

noncomputable section
namespace ItoPort.NominalLogCost
open Set

 def theta : ℝ := 1 / 25
 def kappa : ℝ := 31 / 10
 def xiSq : ℝ := 9 / 100
 def wealthLoss : ℝ := 9 / 5000
 def cost : ℝ := -(kappa / theta) * Real.log (1 - wealthLoss)

theorem shape_eq : 2 * kappa * theta / xiSq = (124 / 45 : ℝ) := by
  norm_num [kappa, theta, xiSq]

theorem cost_eq : cost = (155 / 2 : ℝ) * Real.log ((5000 : ℝ) / 4991) := by
  have hl : Real.log ((5000 : ℝ) / 4991) = -Real.log ((4991 : ℝ) / 5000) := by
    rw [show (5000 : ℝ) / 4991 = ((4991 : ℝ) / 5000)⁻¹ by norm_num, Real.log_inv]
  rw [hl]
  norm_num [cost, kappa, theta, wealthLoss]

theorem cost_bounds :
    cost ∈ Icc (139625700863684 / 1000000000000000)
      (139625700863685 / 1000000000000000) := by
  have hb := ShapeTwoIntervalKernel.log_ratio_bounds 3
    (by norm_num : (0 : ℝ) < 4991 / 5000) (by norm_num : (4991 / 5000 : ℝ) ≤ 1)
  norm_num [ShapeTwoIntervalKernel.logLower, ShapeTwoIntervalKernel.logUpper,
    Finset.sum_range_succ] at hb
  rw [cost_eq]
  constructor <;> linarith [hb.1, hb.2]

theorem cost_pos : 0 < cost := by
  have := cost_bounds.1
  linarith

end ItoPort.NominalLogCost
