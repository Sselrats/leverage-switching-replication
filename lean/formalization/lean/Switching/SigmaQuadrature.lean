import Switching.PairCost

/-!
# Certified brackets for the actual sigma and pair-cost integrals

Real bounds on a finite Theta integral and on a crossing bracket give
enclosures of the full positive-part integral. The tail estimate uses the
residual at the left endpoint, rather than the coarser bound by eta.
All comparison steps concern actual integrals. Rational or polynomial
certificates for the input bounds can be supplied independently.
-/

noncomputable section

namespace Switching.SigmaQuadrature

open Set MeasureTheory
open Switching.EdgeCeiling

/-- A bracket supplies a crossing by the intermediate value theorem. -/
theorem exists_crossing_in_bracket {Theta : ℝ → ℝ} {eta m a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hcont : ContinuousOn Theta (Ici 0))
    (hleft : Theta a ≤ m / (m - eta)) (hright : m / (m - eta) ≤ Theta b) :
    ∃ z ∈ Icc a b, Theta z = m / (m - eta) := by
  exact intermediate_value_Icc hab
    (hcont.mono (fun _ hx => ha.trans hx.1)) ⟨hleft, hright⟩

/-- Integrability follows from the certified finite bracket. -/
theorem sigma_integrable_of_bracket {Theta : ℝ → ℝ} {eta m a b : ℝ}
    (hm : eta < m) (ha : 0 ≤ a) (hab : a ≤ b)
    (hcont : ContinuousOn Theta (Ici 0)) (hmono : MonotoneOn Theta (Ici 0))
    (hleft : Theta a ≤ m / (m - eta)) (hright : m / (m - eta) ≤ Theta b) :
    IntegrableOn (positiveResidual Theta eta m) (Ici 0) := by
  obtain ⟨z, hz, hcross⟩ := exists_crossing_in_bracket ha hab hcont hleft hright
  exact positiveResidual_integrableOn Theta eta m z hm (ha.trans hz.1) hcont hmono hcross

/-- The untruncated area in terms of the ordinary Theta integral. -/
theorem truncatedSigma_eq_integral {Theta : ℝ → ℝ} {eta m a : ℝ}
    (ha : 0 ≤ a) (hcont : ContinuousOn Theta (Ici 0)) :
    truncatedSigma Theta eta m a = m * a - (m - eta) * ∫ x in 0..a, Theta x := by
  have hi : IntervalIntegrable Theta volume 0 a :=
    (hcont.mono (fun x (hx : x ∈ Icc 0 a) => hx.1)).intervalIntegrable_of_Icc ha
  unfold truncatedSigma EdgeCeiling.residual
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 a)
    (hi.const_mul (m - eta)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Certified lower and upper bounds. The upper bound retains the left
endpoint residual, so it improves as the crossing bracket narrows. -/
theorem sigma_bounds_of_bracket {Theta : ℝ → ℝ} {eta m a b I_lower I_upper T_lower : ℝ}
    (hm : eta < m) (ha : 0 ≤ a) (hab : a ≤ b)
    (hcont : ContinuousOn Theta (Ici 0)) (hmono : MonotoneOn Theta (Ici 0))
    (hleft : Theta a ≤ m / (m - eta)) (hright : m / (m - eta) ≤ Theta b)
    (hI_lower : I_lower ≤ ∫ x in 0..a, Theta x)
    (hI_upper : (∫ x in 0..a, Theta x) ≤ I_upper) (hT_lower : T_lower ≤ Theta a) :
    m * a - (m - eta) * I_upper ≤ sigma Theta eta m ∧
      sigma Theta eta m ≤ m * a - (m - eta) * I_lower +
        (m - (m - eta) * T_lower) * (b - a) := by
  obtain ⟨z, hz, hcross⟩ := exists_crossing_in_bracket ha hab hcont hleft hright
  have hz0 : 0 ≤ z := ha.trans hz.1
  have hr : ContinuousOn (residual Theta eta m) (Ici 0) :=
    continuousOn_const.sub (continuousOn_const.mul hcont)
  have hi0 : IntervalIntegrable (residual Theta eta m) volume 0 a :=
    (hr.mono (fun x (hx : x ∈ Icc 0 a) => hx.1)).intervalIntegrable_of_Icc ha
  have hiaz : IntervalIntegrable (residual Theta eta m) volume a z :=
    (hr.mono (fun x (hx : x ∈ Icc a z) => ha.trans hx.1)).intervalIntegrable_of_Icc hz.1
  have hsplit : sigma Theta eta m = truncatedSigma Theta eta m a +
      ∫ x in a..z, residual Theta eta m x := by
    rw [sigma_eq_truncated Theta eta m z hm hz0 hmono hcross]
    exact (intervalIntegral.integral_add_adjacent_intervals hi0 hiaz).symm
  have htail0 : 0 ≤ ∫ x in a..z, residual Theta eta m x := by
    apply intervalIntegral.integral_nonneg hz.1
    intro x hx
    exact residual_nonneg_before Theta eta m z x hm hz0
      ⟨ha.trans hx.1, hx.2⟩ hmono hcross
  have hra : 0 ≤ residual Theta eta m a :=
    residual_nonneg_before Theta eta m z a hm hz0 ⟨ha, hz.1⟩ hmono hcross
  have hres_bound : residual Theta eta m a ≤ m - (m - eta) * T_lower := by
    unfold EdgeCeiling.residual
    nlinarith [mul_le_mul_of_nonneg_left hT_lower (sub_pos.mpr hm).le]
  have htail : (∫ x in a..z, residual Theta eta m x) ≤
      (m - (m - eta) * T_lower) * (b - a) := by
    have hcmp := intervalIntegral.integral_mono_on hz.1 hiaz
      (continuous_const.intervalIntegrable a z)
      (g := fun _ : ℝ => m - (m - eta) * T_lower) (fun x hx => by
        have horder := hmono ha (ha.trans hx.1) hx.1
        have hprod := mul_le_mul_of_nonneg_left horder (sub_pos.mpr hm).le
        unfold EdgeCeiling.residual at hres_bound ⊢
        linarith)
    rw [intervalIntegral.integral_const] at hcmp
    simp only [smul_eq_mul] at hcmp
    have hlen := mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 a)
      (hra.trans hres_bound)
    nlinarith
  rw [hsplit, truncatedSigma_eq_integral ha hcont]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hI_upper (sub_pos.mpr hm).le]
  · nlinarith [mul_le_mul_of_nonneg_left hI_lower (sub_pos.mpr hm).le]

/-- Concrete brackets for the verified CIR kernel. -/
theorem theta_sigma_bounds {F eta m a b I_lower I_upper T_lower : ℝ}
    (hF : 1 < F) (hm : eta < m) (ha : 0 ≤ a) (hab : a ≤ b)
    (hleft : ThetaKernel.theta F a ≤ m / (m - eta))
    (hright : m / (m - eta) ≤ ThetaKernel.theta F b)
    (hI_lower : I_lower ≤ ∫ x in 0..a, ThetaKernel.theta F x)
    (hI_upper : (∫ x in 0..a, ThetaKernel.theta F x) ≤ I_upper)
    (hT_lower : T_lower ≤ ThetaKernel.theta F a) :
    m * a - (m - eta) * I_upper ≤ sigma (ThetaKernel.theta F) eta m ∧
      sigma (ThetaKernel.theta F) eta m ≤ m * a - (m - eta) * I_lower +
        (m - (m - eta) * T_lower) * (b - a) :=
  sigma_bounds_of_bracket hm ha hab (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_monotoneOn hF) hleft hright hI_lower hI_upper hT_lower

/-- The unique positive crossing of the concrete kernel lies in the certified bracket. -/
theorem theta_positive_crossing_in_bracket {F eta m a b : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hm : eta < m)
    (hleft : ThetaKernel.theta F a ≤ m / (m - eta))
    (hright : m / (m - eta) ≤ ThetaKernel.theta F b) :
    ∃ z ∈ Icc a b, 0 < z ∧ ThetaKernel.theta F z = m / (m - eta) := by
  obtain ⟨z, hz, _⟩ := ThetaKernel.exists_unique_positive_crossing hF heta hm
  refine ⟨z, ⟨?_, ?_⟩, hz⟩
  · exact (ThetaKernel.theta_strictMono hF).le_iff_le.mp (by simpa [hz.2] using hleft)
  · exact (ThetaKernel.theta_strictMono hF).le_iff_le.mp (by simpa [hz.2] using hright)

/-- Certified enclosures for twice the actual Gamma-normalized pair cost.
The factor of two is kept explicit, matching the manuscript's edge weight. -/
theorem twice_gammaCost_bounds {F eta i j a b I_lower I_upper T_lower : ℝ}
    (hF : 1 < F) (hij : i < j) (hm : eta < (i + j) / 2)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hleft : ThetaKernel.theta F a ≤ ((i + j) / 2) / ((i + j) / 2 - eta))
    (hright : ((i + j) / 2) / ((i + j) / 2 - eta) ≤ ThetaKernel.theta F b)
    (hI_lower : I_lower ≤ ∫ x in 0..a, ThetaKernel.theta F x)
    (hI_upper : (∫ x in 0..a, ThetaKernel.theta F x) ≤ I_upper)
    (hT_lower : T_lower ≤ ThetaKernel.theta F a) :
    (j - i) * (((i + j) / 2) * a - ((i + j) / 2 - eta) * I_upper) ≤
        2 * PairCost.gammaCost F eta i j ∧
      2 * PairCost.gammaCost F eta i j ≤
        (j - i) * (((i + j) / 2) * a - ((i + j) / 2 - eta) * I_lower +
          ((i + j) / 2 - ((i + j) / 2 - eta) * T_lower) * (b - a)) := by
  obtain ⟨hlower, hupper⟩ := theta_sigma_bounds hF hm ha hab hleft hright
    hI_lower hI_upper hT_lower
  rw [PairCost.twice_gammaCost_eq_sigma hF hij hm]
  exact ⟨mul_le_mul_of_nonneg_left hlower (sub_pos.mpr hij).le,
    mul_le_mul_of_nonneg_left hupper (sub_pos.mpr hij).le⟩

end Switching.SigmaQuadrature

end
