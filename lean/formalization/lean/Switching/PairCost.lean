import Switching.CIRRatio

/-!
# The explicit pair-cost integral and its universal edge ceiling

The functions in this file are the explicit `B`, `G`, and positive-part
integral from the paper. In the low-premium case the integral is exactly
one half of `(j-i) * sigma`, for the concrete density ratio proved in
`CIRRatio`. Its integrability, positivity, and strict edge ceiling are
therefore consequences of the verified analytic kernel.

This proves an identity and bounds for explicit real integrals. It does
not identify this integral with a stochastic-control critical switching
cost or prove optimality of a switching strategy.
-/

noncomputable section

namespace Switching.PairCost

open MeasureTheory Set

/-- The zero-fee stationary reward in the paper's normalization. -/
def meanReward (eta l : ℝ) : ℝ := eta * l - l ^ 2 / 2

/-- The explicit pair primitive `G_ij`. -/
def pairCurve (C F eta i j x : ℝ) : ℝ :=
  meanReward eta i + (j - i) *
    ((eta - (i + j) / 2) * CIRRatio.cumulative C F x +
      ((i + j) / 2) * CIRRatio.flux C F x)

/-- The positive-part integrand `(G-max(B_i,B_j))_+/q`. -/
def integrand (C F eta i j x : ℝ) : ℝ :=
  max (pairCurve C F eta i j x - max (meanReward eta i) (meanReward eta j)) 0 /
    CIRRatio.flux C F x

/-- The explicit pair-cost formula, integrated over the positive half-line. -/
def cost (C F eta i j : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Ioi 0, integrand C F eta i j x

/-- The same formula with the manuscript's Gamma density normalization. -/
def gammaCost (F eta i j : ℝ) : ℝ :=
  cost (CIRRatio.gammaNormalization F) F eta i j

theorem meanReward_sub (eta i j : ℝ) :
    meanReward eta j - meanReward eta i = (j - i) * (eta - (i + j) / 2) := by
  unfold meanReward
  ring

theorem meanReward_lt {eta i j : ℝ} (hij : i < j) (hm : eta < (i + j) / 2) :
    meanReward eta j < meanReward eta i := by
  have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hij) (sub_neg.mpr hm)
  rw [← meanReward_sub] at hneg
  linarith

theorem max_meanReward_eq_left {eta i j : ℝ} (hij : i < j)
    (hm : eta < (i + j) / 2) :
    max (meanReward eta i) (meanReward eta j) = meanReward eta i :=
  max_eq_left (meanReward_lt hij hm).le

theorem density_pos {C F x : ℝ} (hC : 0 < C) (hx : 0 < x) :
    0 < CIRRatio.density C F x :=
  mul_pos (mul_pos hC (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

theorem flux_pos {C F x : ℝ} (hC : 0 < C) (hF : 0 < F) (hx : 0 < x) :
    0 < CIRRatio.flux C F x :=
  div_pos (mul_pos hx (density_pos hC hx)) hF

private theorem positivePart_scale_div (q d r : ℝ) (hq : 0 < q) (hd : 0 ≤ d) :
    max (q * (d * r)) 0 / q = d * max r 0 := by
  have hmax : max (q * (d * r)) 0 = q * (d * max r 0) := by
    simp only [mul_max_of_nonneg _ _ hd, mul_max_of_nonneg _ _ hq.le, mul_zero]
  rw [hmax]
  field_simp

/-- Pointwise reduction on `x>0`; the singular endpoint is not divided by. -/
theorem integrand_eq_positiveResidual {C F eta i j x : ℝ}
    (hC : 0 < C) (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2)
    (hx : 0 < x) :
    integrand C F eta i j x =
      (j - i) * EdgeCeiling.positiveResidual (ThetaKernel.theta F) eta ((i + j) / 2) x := by
  have hq := flux_pos hC (ThetaKernel.parameter_pos hF) hx
  have hP := (div_eq_iff hq.ne').mp
    (CIRRatio.cumulative_div_flux C F x hC.ne' (ThetaKernel.parameter_pos hF).ne' hx)
  have hexcess : pairCurve C F eta i j x - max (meanReward eta i) (meanReward eta j) =
      CIRRatio.flux C F x * ((j - i) *
        EdgeCeiling.residual (ThetaKernel.theta F) eta ((i + j) / 2) x) := by
    rw [max_meanReward_eq_left hij hm]
    unfold pairCurve EdgeCeiling.residual
    rw [hP]
    ring
  unfold integrand EdgeCeiling.positiveResidual
  rw [hexcess]
  exact positivePart_scale_div _ _ _ hq (sub_nonneg.mpr hij.le)

/-- The explicit area formula is exactly the sigma edge weight. This identity
does not assume integrability; integrability in the paper's positive-premium
regime is proved separately below. -/
theorem twice_cost_eq_sigma {C F eta i j : ℝ}
    (hC : 0 < C) (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2) :
    2 * cost C F eta i j =
      (j - i) * EdgeCeiling.sigma (ThetaKernel.theta F) eta ((i + j) / 2) := by
  have hI : (∫ x in Ioi 0, integrand C F eta i j x) =
      ∫ x in Ioi 0, (j - i) *
        EdgeCeiling.positiveResidual (ThetaKernel.theta F) eta ((i + j) / 2) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact integrand_eq_positiveResidual hC hF hij hm hx
  unfold cost
  rw [hI, integral_const_mul, ← integral_Ici_eq_integral_Ioi]
  unfold EdgeCeiling.sigma
  ring

/-- The raw positive-part quotient is integrable despite the denominator
vanishing at the excluded endpoint zero. -/
theorem integrand_integrable {C F eta i j : ℝ}
    (hC : 0 < C) (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) :
    IntegrableOn (integrand C F eta i j) (Ioi 0) := by
  have hbase := EdgeCeiling.sigma_integrable (ThetaKernel.theta F) eta (F / (F + 1))
    ((i + j) / 2) heta (ThetaKernel.tangent_coefficient_pos hF) hm
    (ThetaKernel.theta_continuousOn hF) (ThetaKernel.theta_zero hF)
    (ThetaKernel.theta_monotoneOn hF) (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)
  have hsubset : Ioi (0 : ℝ) ⊆ Ici 0 := by
    intro x hx
    change 0 ≤ x
    exact le_of_lt hx
  have hopen := hbase.mono_set hsubset
  exact IntegrableOn.congr_fun (hopen.const_mul (j - i))
    (fun _ hx => (integrand_eq_positiveResidual hC hF hij hm hx).symm) measurableSet_Ioi

theorem cost_pos {C F eta i j : ℝ}
    (hC : 0 < C) (hF : 1 < F) (heta : 0 < eta)
    (hij : i < j) (hm : eta < (i + j) / 2) :
    0 < cost C F eta i j := by
  have hs := EdgeCeiling.sigma_pos (ThetaKernel.theta F) eta (F / (F + 1))
    ((i + j) / 2) heta (ThetaKernel.tangent_coefficient_pos hF) hm
    (ThetaKernel.theta_continuousOn hF) (ThetaKernel.theta_zero hF)
    (ThetaKernel.theta_monotoneOn hF) (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)
  have hcost := twice_cost_eq_sigma hC hF hij hm
  have hpos := mul_pos (sub_pos.mpr hij) hs
  linarith

theorem twice_gammaCost_eq_sigma {F eta i j : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2) :
    2 * gammaCost F eta i j =
      (j - i) * EdgeCeiling.sigma (ThetaKernel.theta F) eta ((i + j) / 2) :=
  twice_cost_eq_sigma (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
    hF hij hm

/-- The strict universal edge bound now applies to the raw pair-cost integral. -/
theorem twice_cost_lt_ceiling {C F eta i j : ℝ}
    (hC : 0 < C) (hF : 1 < F) (heta : 0 < eta) (hi : eta ≤ i) (hij : i < j) :
    2 * cost C F eta i j < eta ^ 2 / (F / (F + 1)) := by
  rw [twice_cost_eq_sigma hC hF hij (by linarith)]
  exact ThetaKernel.edge_lt_ceiling hF heta hi hij

/-- The manuscript's Gamma-normalized formula satisfies `2*c_ij < W`. -/
theorem twice_gammaCost_lt_paperW {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : eta ≤ i) (hij : i < j) :
    2 * gammaCost F eta i j < (1 + 1 / F) * eta ^ 2 := by
  rw [← CIRRatio.ceiling_eq_paperW hF eta]
  exact twice_cost_lt_ceiling
    (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF)) hF heta hi hij

end Switching.PairCost
