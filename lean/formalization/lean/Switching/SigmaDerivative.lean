import Switching.CIRRatio
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The crossing and the derivative of the actual sigma integral

The crossing is defined by the inverse of the explicit Theta kernel. In the
manuscript regime it is positive, continuous in the midpoint, and strictly
decreasing. The derivative of sigma is then proved by an envelope squeeze:
the genuine integral at either crossing supplies a trial lower bound at the
other midpoint. No differentiability of the crossing or of sigma is assumed.

These are statements about the explicit real functions. No stochastic
optimality or interpretation as a controlled switching cost is asserted.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open Switching.EdgeCeiling

namespace Switching.SigmaDerivative

/-- The inverse-kernel crossing. Its characterization below is used only
on the open manuscript domain `eta < m`. -/
def crossing (F eta m : ℝ) : ℝ :=
  Function.invFun (ThetaKernel.theta F) (m / (m - eta))

theorem theta_crossing {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    ThetaKernel.theta F (crossing F eta m) = m / (m - eta) := by
  obtain ⟨z, hz, _⟩ := ThetaKernel.exists_unique_positive_crossing hF heta hm
  exact Function.invFun_eq ⟨z, hz.2⟩

theorem crossing_pos {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) : 0 < crossing F eta m := by
  obtain ⟨z, hz, _⟩ := ThetaKernel.exists_unique_positive_crossing hF heta hm
  have heq := (ThetaKernel.theta_strictMono hF).injective
    ((theta_crossing hF heta hm).trans hz.2.symm)
  exact heq.symm ▸ hz.1

theorem crossing_eq_of_theta_eq {F eta m z : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m)
    (hz : ThetaKernel.theta F z = m / (m - eta)) :
    crossing F eta m = z :=
  (ThetaKernel.theta_strictMono hF).injective
    ((theta_crossing hF heta hm).trans hz.symm)

/-- Increasing the midpoint strictly lowers the positive crossing. -/
theorem crossing_strictAntiOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    StrictAntiOn (crossing F eta) (Ioi eta) := by
  intro m hm n hn hmn
  apply (ThetaKernel.theta_strictMono hF).lt_iff_lt.mp
  rw [theta_crossing hF heta hn, theta_crossing hF heta hm]
  apply (div_lt_div_iff₀ (sub_pos.mpr hn) (sub_pos.mpr hm)).2
  nlinarith

/-- Continuity follows from the strict order of the actual kernel and
continuity of the target ratio; no inverse differentiability is required. -/
theorem crossing_continuousAt {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) : ContinuousAt (crossing F eta) m := by
  have hr : ContinuousAt (fun n : ℝ => n / (n - eta)) m :=
    continuousAt_id.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hm.ne')
  have hdomain : ∀ᶠ n : ℝ in 𝓝 m, eta < n := eventually_gt_nhds hm
  apply tendsto_order.2
  constructor
  · intro z hz
    have hlt : ThetaKernel.theta F z < m / (m - eta) := by
      rw [← theta_crossing hF heta hm]
      exact ThetaKernel.theta_strictMono hF hz
    filter_upwards [hdomain, hr.tendsto.eventually (eventually_gt_nhds hlt)] with n hn hzn
    apply (ThetaKernel.theta_strictMono hF).lt_iff_lt.mp
    simpa only [theta_crossing hF heta hn] using hzn
  · intro z hz
    have hlt : m / (m - eta) < ThetaKernel.theta F z := by
      rw [← theta_crossing hF heta hm]
      exact ThetaKernel.theta_strictMono hF hz
    filter_upwards [hdomain, hr.tendsto.eventually (eventually_lt_nhds hlt)] with n hn hnz
    apply (ThetaKernel.theta_strictMono hF).lt_iff_lt.mp
    simpa only [theta_crossing hF heta hn] using hnz

theorem crossing_continuousOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContinuousOn (crossing F eta) (Ioi eta) :=
  fun _ hm => (crossing_continuousAt hF heta hm).continuousWithinAt

/-- The manuscript's `K` is the primitive of `Theta - 1`. -/
theorem primitive_continuous {F : ℝ} (hF : 1 < F) :
    Continuous (primitive (ThetaKernel.theta F)) := by
  apply continuous_iff_continuousAt.2
  intro z
  exact (((ThetaKernel.theta_continuous hF).sub continuous_const).integral_hasStrictDerivAt
    0 z).hasDerivAt.continuousAt

theorem sigma_eq_at_crossing {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    sigma (ThetaKernel.theta F) eta m =
      eta * crossing F eta m - (m - eta) *
        primitive (ThetaKernel.theta F) (crossing F eta m) := by
  rw [sigma_eq_truncated _ eta m (crossing F eta m) hm
    (crossing_pos hF heta hm).le (ThetaKernel.theta_monotoneOn hF)
    (theta_crossing hF heta hm)]
  exact truncatedSigma_eq _ eta m _ (crossing_pos hF heta hm).le
    (ThetaKernel.theta_continuousOn hF)

/-- Every nonnegative endpoint is a genuine integral trial bound. -/
theorem trial_le_sigma {F eta m z : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) (hz : 0 ≤ z) :
    eta * z - (m - eta) * primitive (ThetaKernel.theta F) z ≤
      sigma (ThetaKernel.theta F) eta m := by
  rw [← truncatedSigma_eq _ eta m z hz (ThetaKernel.theta_continuousOn hF)]
  exact SigmaAsymptotics.truncatedSigma_le_sigma _ eta (F / (F + 1)) m z
    heta (ThetaKernel.tangent_coefficient_pos hF) hm hz
    (ThetaKernel.theta_continuousOn hF) (ThetaKernel.theta_zero hF)
    (ThetaKernel.theta_monotoneOn hF) (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)

/-- The two actual maximizers bound the difference of optimal values. -/
theorem sigma_difference_bounds {F eta m n : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) (hn : eta < n) :
    (n - m) * (-primitive (ThetaKernel.theta F) (crossing F eta m)) ≤
        sigma (ThetaKernel.theta F) eta n - sigma (ThetaKernel.theta F) eta m ∧
    sigma (ThetaKernel.theta F) eta n - sigma (ThetaKernel.theta F) eta m ≤
        (n - m) * (-primitive (ThetaKernel.theta F) (crossing F eta n)) := by
  have htrialm := trial_le_sigma hF heta hn (crossing_pos hF heta hm).le
  have htrialn := trial_le_sigma hF heta hm (crossing_pos hF heta hn).le
  have heqm := sigma_eq_at_crossing hF heta hm
  have heqn := sigma_eq_at_crossing hF heta hn
  constructor <;> nlinarith

/-- Elementary secant form of the envelope squeeze, valid from either side. -/
theorem sigma_slope_bounds {F eta m n : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) (hn : eta < n) (hne : n ≠ m) :
    min (-primitive (ThetaKernel.theta F) (crossing F eta m))
        (-primitive (ThetaKernel.theta F) (crossing F eta n)) ≤
      slope (sigma (ThetaKernel.theta F) eta) m n ∧
    slope (sigma (ThetaKernel.theta F) eta) m n ≤
      max (-primitive (ThetaKernel.theta F) (crossing F eta m))
        (-primitive (ThetaKernel.theta F) (crossing F eta n)) := by
  obtain ⟨hl, hu⟩ := sigma_difference_bounds hF heta hm hn
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · constructor
    · apply le_trans (min_le_right _ _)
      apply (le_div_iff_of_neg (sub_neg.mpr hnm)).2
      nlinarith
    · apply le_trans _ (le_max_left _ _)
      apply (div_le_iff_of_neg (sub_neg.mpr hnm)).2
      nlinarith
  · constructor
    · apply le_trans (min_le_left _ _)
      apply (le_div_iff₀ (sub_pos.mpr hmn)).2
      nlinarith
    · apply le_trans _ (le_max_right _ _)
      apply (div_le_iff₀ (sub_pos.mpr hmn)).2
      nlinarith

/-- The actual positive-part half-line integral has the envelope derivative
`sigma'(m) = -K(z(m))` on the whole manuscript domain. -/
theorem sigma_hasDerivAt {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    HasDerivAt (sigma (ThetaKernel.theta F) eta)
      (-primitive (ThetaKernel.theta F) (crossing F eta m)) m := by
  apply hasDerivAt_iff_tendsto_slope.2
  have hk : Tendsto (fun n => -primitive (ThetaKernel.theta F) (crossing F eta n))
      (𝓝[≠] m) (𝓝 (-primitive (ThetaKernel.theta F) (crossing F eta m))) :=
    (((primitive_continuous hF).continuousAt.comp
      (crossing_continuousAt hF heta hm)).neg).tendsto.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ => -primitive (ThetaKernel.theta F) (crossing F eta m))
      (𝓝[≠] m) (𝓝 (-primitive (ThetaKernel.theta F) (crossing F eta m))) :=
    tendsto_const_nhds
  have hl := hc.min hk
  have hu := hc.max hk
  simp only [min_self] at hl
  simp only [max_self] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_nhds hm |>.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with n hn hne
    exact (sigma_slope_bounds hF heta hm hn hne).1
  · filter_upwards [eventually_gt_nhds hm |>.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with n hn hne
    exact (sigma_slope_bounds hF heta hm hn hne).2

theorem sigma_deriv {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    deriv (sigma (ThetaKernel.theta F) eta) m =
      -primitive (ThetaKernel.theta F) (crossing F eta m) :=
  (sigma_hasDerivAt hF heta hm).deriv

theorem sigma_continuousOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContinuousOn (sigma (ThetaKernel.theta F) eta) (Ioi eta) :=
  fun _ hm => (sigma_hasDerivAt hF heta hm).continuousAt.continuousWithinAt

/-- Sigma is continuously differentiable on the open admissible domain. -/
theorem sigma_deriv_continuousOn {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    ContinuousOn (deriv (sigma (ThetaKernel.theta F) eta)) (Ioi eta) := by
  have hc : ContinuousOn (fun m => -primitive (ThetaKernel.theta F) (crossing F eta m))
      (Ioi eta) :=
    ((primitive_continuous hF).comp_continuousOn (crossing_continuousOn hF heta)).neg
  exact hc.congr (fun _ hm => sigma_deriv hF heta hm)

theorem sigma_deriv_neg {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    deriv (sigma (ThetaKernel.theta F) eta) m < 0 := by
  rw [sigma_deriv hF heta hm]
  have hk := ThetaKernel.tangent_coefficient_pos hF
  have hl := primitive_gt_quadratic (ThetaKernel.theta F) (F / (F + 1))
    (crossing F eta m) (crossing_pos hF heta hm) (ThetaKernel.theta_continuousOn hF)
    (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)
  have hn : 0 ≤ F / (F + 1) * crossing F eta m ^ 2 / 2 := by positivity
  linarith

/-- The same derivative for sigma defined using the paper's explicit
normalized Gamma density ratio. -/
theorem cir_sigma_hasDerivAt {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    HasDerivAt (CIRRatio.sigma F eta)
      (-primitive (ThetaKernel.theta F) (crossing F eta m)) m := by
  rw [CIRRatio.sigma_eq_theta hF eta]
  exact sigma_hasDerivAt hF heta hm

theorem cir_sigma_deriv {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    deriv (CIRRatio.sigma F eta) m =
      -primitive (ThetaKernel.theta F) (crossing F eta m) :=
  (cir_sigma_hasDerivAt hF heta hm).deriv

end Switching.SigmaDerivative
