import Switching.GeneratorIdentity
import Switching.GammaMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Explicit Gamma moments and the CIR Lyapunov function

The function `x - log x` has the stated CIR differential-operator identity
on the positive half-line. Its lower bounds and boundary divergence are
analytic properties of this explicit function. Negative real-power moments
are evaluated against the explicit shape-equals-rate Gamma probability law.

No process-time moment estimate, stochastic recurrence, ergodicity, or
invariant-law identification is asserted.
-/

noncomputable section

namespace Switching.GammaLyapunov

open MeasureTheory Set Filter
open scoped Topology

/-- The explicit Lyapunov function, used only on the positive state space. -/
def lyapunov (x : ℝ) : ℝ := x - Real.log x

theorem lyapunov_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt lyapunov (1 - x⁻¹) x :=
  (hasDerivAt_id x).sub (Real.hasDerivAt_log hx.ne')

theorem deriv_lyapunov {x : ℝ} (hx : 0 < x) :
    deriv lyapunov x = 1 - x⁻¹ :=
  (lyapunov_hasDerivAt hx).deriv

theorem deriv_lyapunov_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv lyapunov) (x ^ 2)⁻¹ x := by
  have hd := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_inv hx.ne')
  have heq : deriv lyapunov =ᶠ[𝓝 x] (fun y => 1 - y⁻¹) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact deriv_lyapunov hy
  simpa only [zero_sub, neg_neg] using hd.congr_of_eventuallyEq heq

theorem deriv_deriv_lyapunov {x : ℝ} (hx : 0 < x) :
    deriv (deriv lyapunov) x = (x ^ 2)⁻¹ :=
  (deriv_lyapunov_hasDerivAt hx).deriv

/-- The identity is derived from the actual first and second derivatives. -/
theorem generator_lyapunov {F x : ℝ} (hx : 0 < x) :
    GeneratorIdentity.generator F lyapunov x =
      2 - x - (1 - 1 / F) / x := by
  unfold GeneratorIdentity.generator
  rw [deriv_lyapunov hx, deriv_deriv_lyapunov hx]
  field_simp
  ring

theorem generator_lyapunov_le_two_sub_state {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    GeneratorIdentity.generator F lyapunov x ≤ 2 - x := by
  rw [generator_lyapunov hx]
  have hc : 0 ≤ 1 - 1 / F := by
    have := (div_le_one (ThetaKernel.parameter_pos hF)).2 hF.le
    linarith
  exact sub_le_self _ (div_nonneg hc hx.le)

/-- A strict negative drift bound outside an explicit positive compact interval.
This is only a pointwise differential inequality, with no stochastic conclusion. -/
theorem generator_lyapunov_le_neg_one {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hout : x ≤ (1 - 1 / F) / 3 ∨ 3 ≤ x) :
    GeneratorIdentity.generator F lyapunov x ≤ -1 := by
  rcases hout with hsmall | hlarge
  · have hquot : 3 ≤ (1 - 1 / F) / x := by
      apply (le_div_iff₀ hx).2
      linarith
    rw [generator_lyapunov hx]
    linarith
  · have hbound := generator_lyapunov_le_two_sub_state hF hx
    linarith

theorem one_le_lyapunov {x : ℝ} (hx : 0 < x) : 1 ≤ lyapunov x := by
  have hlog := Real.log_le_sub_one_of_pos hx
  unfold lyapunov
  linarith

theorem neg_log_le_lyapunov {x : ℝ} (hx : 0 ≤ x) : -Real.log x ≤ lyapunov x := by
  unfold lyapunov
  linarith

/-- A linear lower bound provides coercivity at the upper boundary. -/
theorem linear_le_lyapunov {x : ℝ} (hx : 0 < x) :
    x / 2 + 1 - Real.log 2 ≤ lyapunov x := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog
  unfold lyapunov
  linarith

theorem lyapunov_tendsto_zero : Tendsto lyapunov (𝓝[>] 0) atTop := by
  have hlog := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  apply tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ hlog
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact neg_log_le_lyapunov hx.le

theorem lyapunov_tendsto_atTop : Tendsto lyapunov atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_gt_atTop (max 0 (2 * (b - 1 + Real.log 2)))] with x hx
  have hxpos : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxb : 2 * (b - 1 + Real.log 2) < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hlower := linear_le_lyapunov hxpos
  linarith

/-- Every positive-state sublevel is bounded above and bounded away from zero. -/
theorem lyapunov_sublevel_bounds {x R : ℝ} (hx : 0 < x) (hR : lyapunov x ≤ R) :
    Real.exp (-R) ≤ x ∧ x ≤ 2 * (R - 1 + Real.log 2) := by
  constructor
  · have hlower := neg_log_le_lyapunov hx.le
    have hlog : -R ≤ Real.log x := by linarith
    simpa only [Real.exp_log hx] using Real.exp_le_exp.mpr hlog
  · have hlower := linear_le_lyapunov hx
    linarith

theorem negativePower_integrand {F p x : ℝ} (hx : 0 < x) :
    x ^ (-p) * GammaMeasure.density F x =
      CIRRatio.gammaNormalization F *
        (x ^ ((F - p) - 1) * Real.exp (-(F * x))) := by
  have hp : x ^ (-p) * x ^ (F - 1) = x ^ ((F - p) - 1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  unfold GammaMeasure.density CIRRatio.density
  rw [neg_mul, ← hp]
  ring

/-- The Gamma integral evaluates every moment of order `-p` with `p < F`.
No nonnegativity assumption on `p` is needed. -/
theorem integral_negativePower {F p : ℝ} (hF : 1 < F) (hp : p < F) :
    (∫ x, x ^ (-p) ∂GammaMeasure.law F) =
      F ^ p * Real.Gamma (F - p) / Real.Gamma F := by
  have hFpos := ThetaKernel.parameter_pos hF
  rw [GammaMeasure.integral_law hF]
  have heq : (∫ x in Ioi (0 : ℝ), x ^ (-p) * GammaMeasure.density F x) =
      CIRRatio.gammaNormalization F *
        (∫ x in Ioi (0 : ℝ), x ^ ((F - p) - 1) * Real.exp (-(F * x))) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hx => negativePower_integrand hx
  rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hp) hFpos,
    Real.div_rpow zero_le_one hFpos.le, Real.one_rpow,
    Real.rpow_sub hFpos]
  unfold CIRRatio.gammaNormalization
  field_simp [(Real.Gamma_pos_of_pos hFpos).ne',
    (Real.rpow_pos_of_pos hFpos F).ne', (Real.rpow_pos_of_pos hFpos p).ne']

/-- The positive moment formula proves genuine Bochner integrability. -/
theorem integrable_negativePower {F p : ℝ} (hF : 1 < F) (hp : p < F) :
    Integrable (fun x : ℝ => x ^ (-p)) (GammaMeasure.law F) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_negativePower hF hp]
  exact (div_pos (mul_pos (Real.rpow_pos_of_pos (ThetaKernel.parameter_pos hF) p)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hp)))
      (Real.Gamma_pos_of_pos (ThetaKernel.parameter_pos hF))).ne'

/-- The inverse first moment follows from `Gamma(F)=(F-1)*Gamma(F-1)`. -/
theorem integral_inv {F : ℝ} (hF : 1 < F) :
    (∫ x, x⁻¹ ∂GammaMeasure.law F) = F / (F - 1) := by
  have hm : 0 < F - 1 := sub_pos.mpr hF
  have hrec : Real.Gamma F = (F - 1) * Real.Gamma (F - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one hm.ne'
  have h := integral_negativePower hF hF
  simp only [Real.rpow_neg_one, Real.rpow_one] at h
  rw [h, hrec]
  field_simp [(Real.Gamma_pos_of_pos hm).ne']

theorem integrable_inv {F : ℝ} (hF : 1 < F) :
    Integrable (fun x : ℝ => x⁻¹) (GammaMeasure.law F) := by
  simpa only [Real.rpow_neg_one] using integrable_negativePower hF hF

end Switching.GammaLyapunov

end
