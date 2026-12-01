import Switching.SigmaDerivative
import Switching.ThetaDerivative
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The crossing derivative and the strictly positive second derivative of sigma

The actual beta-integral derivative of Theta is strictly positive. The
verified crossing identity and continuity therefore allow differentiation
of `Theta(z(m)) = m/(m-eta)` by the local inverse-chain theorem. Combining
this with the already proved envelope formula gives
`sigma''(m) = eta^2 / ((m-eta)^3 * Theta'(z(m))) > 0`.

Every derivative here is the actual classical derivative of the existing
crossing and integral sigma definitions. The only final parameter premises
are `F > 1`, `eta > 0`, and `m > eta`.
-/

noncomputable section

namespace Switching.SigmaSecondDerivative

open Set Filter MeasureTheory
open scoped Topology
open EdgeCeiling SigmaDerivative

theorem ratio_hasDerivAt {eta m : ℝ} (hm : eta < m) :
    HasDerivAt (fun n : ℝ => n / (n - eta)) (-eta / (m - eta) ^ 2) m := by
  convert (hasDerivAt_id m).div ((hasDerivAt_id m).sub_const eta)
    (sub_pos.mpr hm).ne' using 1
  · rfl
  · dsimp
    ring

/-- The crossing derivative is obtained from the actual inverse relation;
its differentiability is not an assumption. -/
theorem crossing_hasDerivAt {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    HasDerivAt (crossing F eta)
      (-eta / ((m - eta) ^ 2 * deriv (ThetaKernel.theta F) (crossing F eta m))) m := by
  have htheta := (ThetaDerivative.theta_hasDerivAt hF (crossing F eta m)).differentiableAt.hasDerivAt
  have hcomp : ThetaKernel.theta F ∘ crossing F eta =ᶠ[𝓝 m]
      (fun n => n / (n - eta)) := by
    filter_upwards [eventually_gt_nhds hm] with n hn
    exact theta_crossing hF heta hn
  have hd := HasDerivAt.of_comp_left (crossing_continuousAt hF heta hm)
    htheta (ratio_hasDerivAt hm) (ThetaDerivative.theta_deriv_pos hF _).ne' hcomp
  simpa only [div_div] using hd

theorem crossing_deriv {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    deriv (crossing F eta) m =
      -eta / ((m - eta) ^ 2 * deriv (ThetaKernel.theta F) (crossing F eta m)) :=
  (crossing_hasDerivAt hF heta hm).deriv

theorem crossing_deriv_neg {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) : deriv (crossing F eta) m < 0 := by
  rw [crossing_deriv hF heta hm]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos heta)
    (mul_pos (sq_pos_of_pos (sub_pos.mpr hm)) (ThetaDerivative.theta_deriv_pos hF _))

theorem crossing_deriv_continuousOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContinuousOn (deriv (crossing F eta)) (Ioi eta) := by
  have hc := (ThetaDerivative.theta_deriv_continuous hF).comp_continuousOn
    (crossing_continuousOn hF heta)
  have hlin : ContinuousOn (fun m : ℝ => m - eta) (Ioi eta) :=
    continuousOn_id.sub continuousOn_const
  have hden := (hlin.pow 2).mul hc
  have hformula : ContinuousOn
      (fun m => -eta / ((m - eta) ^ 2 * deriv (ThetaKernel.theta F) (crossing F eta m)))
      (Ioi eta) := continuousOn_const.div hden (fun m hm =>
        (mul_pos (sq_pos_of_pos (sub_pos.mpr hm)) (ThetaDerivative.theta_deriv_pos hF _)).ne')
  exact hformula.congr (fun _ hm => crossing_deriv hF heta hm)

theorem primitive_hasDerivAt {F : ℝ} (hF : 1 < F) (z : ℝ) :
    HasDerivAt (primitive (ThetaKernel.theta F)) (ThetaKernel.theta F z - 1) z :=
  (((ThetaKernel.theta_continuous hF).sub continuous_const).integral_hasStrictDerivAt 0 z).hasDerivAt

/-- Differentiating the established envelope formula yields the stated
second derivative, with all factors of `m-eta` retained. -/
theorem sigma_second_hasDerivAt {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    HasDerivAt (deriv (sigma (ThetaKernel.theta F) eta))
      (eta ^ 2 / ((m - eta) ^ 3 * deriv (ThetaKernel.theta F) (crossing F eta m))) m := by
  have hd := ((primitive_hasDerivAt hF (crossing F eta m)).comp m
    (crossing_hasDerivAt hF heta hm)).neg
  have heq : deriv (sigma (ThetaKernel.theta F) eta) =ᶠ[𝓝 m]
      (fun n => -primitive (ThetaKernel.theta F) (crossing F eta n)) := by
    filter_upwards [eventually_gt_nhds hm] with n hn
    exact sigma_deriv hF heta hn
  have hresult := hd.congr_of_eventuallyEq heq
  convert hresult using 1
  rw [theta_crossing hF heta hm]
  have hm0 := (sub_pos.mpr hm).ne'
  have ht0 := (ThetaDerivative.theta_deriv_pos hF (crossing F eta m)).ne'
  field_simp
  ring

theorem sigma_second_deriv {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    deriv (deriv (sigma (ThetaKernel.theta F) eta)) m =
      eta ^ 2 / ((m - eta) ^ 3 * deriv (ThetaKernel.theta F) (crossing F eta m)) :=
  (sigma_second_hasDerivAt hF heta hm).deriv

theorem sigma_second_deriv_pos {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    0 < deriv (deriv (sigma (ThetaKernel.theta F) eta)) m := by
  rw [sigma_second_deriv hF heta hm]
  exact div_pos (sq_pos_of_pos heta)
    (mul_pos (pow_pos (sub_pos.mpr hm) 3) (ThetaDerivative.theta_deriv_pos hF _))

theorem sigma_second_deriv_continuousOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContinuousOn (deriv (deriv (sigma (ThetaKernel.theta F) eta))) (Ioi eta) := by
  have hc := (ThetaDerivative.theta_deriv_continuous hF).comp_continuousOn
    (crossing_continuousOn hF heta)
  have hlin : ContinuousOn (fun m : ℝ => m - eta) (Ioi eta) :=
    continuousOn_id.sub continuousOn_const
  have hden := (hlin.pow 3).mul hc
  have hformula : ContinuousOn
      (fun m => eta ^ 2 / ((m - eta) ^ 3 * deriv (ThetaKernel.theta F) (crossing F eta m)))
      (Ioi eta) := continuousOn_const.div hden (fun m hm =>
        (mul_pos (pow_pos (sub_pos.mpr hm) 3) (ThetaDerivative.theta_deriv_pos hF _)).ne')
  exact hformula.congr (fun _ hm => sigma_second_deriv hF heta hm)

theorem sigma_contDiffOn_two {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContDiffOn ℝ 2 (sigma (ThetaKernel.theta F) eta) (Ioi eta) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hm => (sigma_hasDerivAt hF heta hm).differentiableAt.differentiableWithinAt,
    by norm_num, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ hm => (sigma_second_hasDerivAt hF heta hm).differentiableAt.differentiableWithinAt,
    by norm_num, ?_⟩
  exact contDiffOn_zero.mpr (sigma_second_deriv_continuousOn hF heta)

/-- The actual normalized Gamma density-ratio version inherits the formula. -/
theorem cir_sigma_second_hasDerivAt {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    HasDerivAt (deriv (CIRRatio.sigma F eta))
      (eta ^ 2 / ((m - eta) ^ 3 * deriv (ThetaKernel.theta F) (crossing F eta m))) m := by
  rw [CIRRatio.sigma_eq_theta hF eta]
  exact sigma_second_hasDerivAt hF heta hm

theorem cir_sigma_second_deriv {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    deriv (deriv (CIRRatio.sigma F eta)) m =
      eta ^ 2 / ((m - eta) ^ 3 * deriv (ThetaKernel.theta F) (crossing F eta m)) :=
  (cir_sigma_second_hasDerivAt hF heta hm).deriv

theorem cir_sigma_second_deriv_pos {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) : 0 < deriv (deriv (CIRRatio.sigma F eta)) m := by
  rw [CIRRatio.sigma_eq_theta hF eta]
  exact sigma_second_deriv_pos hF heta hm

theorem cir_sigma_contDiffOn_two {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContDiffOn ℝ 2 (CIRRatio.sigma F eta) (Ioi eta) := by
  rw [CIRRatio.sigma_eq_theta hF eta]
  exact sigma_contDiffOn_two hF heta

end Switching.SigmaSecondDerivative

end
