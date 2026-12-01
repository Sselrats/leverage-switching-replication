import ItoPort.RecurrentDensityGeometry
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp

/-!
# The unit-mean inverse-Gamma density in the GARCH discussion

For beta>0, shape=beta+1 and inverse-Gamma scale=beta. An actual inverse
change of variables and Euler's Gamma integral prove normalization and
first moment one. The explicit flux solves q'=(1-x)f and vanishes at both
boundaries. Taking beta=2/sigma^2 identifies q with (sigma^2/2)x^2 f.
This is an analytic stationary-density certificate, not an existence or
invariance theorem for a GARCH stochastic process.
-/
noncomputable section
namespace ItoPort.InverseGammaDensity
open Set MeasureTheory Filter
open scoped Topology ENNReal

private theorem inv_image_Ioi : (fun x : ℝ => x⁻¹) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change 0 < y⁻¹
    exact inv_pos.mpr (show 0 < y from hy)
  · intro hx
    exact ⟨x⁻¹, show x⁻¹ ∈ Ioi (0 : ℝ) from inv_pos.mpr (show 0 < x from hx), inv_inv x⟩

theorem integral_inverse_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), x ^ (-a - 1) * Real.exp (-b * x⁻¹)) =
      (1 / b) ^ a * Real.Gamma a := by
  have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x (hx : x ∈ Ioi (0 : ℝ)) => (hasDerivAt_inv hx.ne').hasDerivWithinAt)
    (inv_injective.injOn : InjOn (fun x : ℝ => x⁻¹) (Ioi 0))
    (fun x : ℝ => x ^ (a - 1) * Real.exp (-(b * x)))
  rw [inv_image_Ioi, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb] at hc
  rw [hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := hx
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_pow, abs_of_pos hx0]
  rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast x 2,
    ← Real.rpow_neg hx0.le, ← mul_assoc, ← Real.rpow_add hx0]
  congr 2 <;> ring

def normalizer (b : ℝ) : ℝ := b ^ (b + 1) / Real.Gamma (b + 1)
def density (b x : ℝ) : ℝ := normalizer b * x ^ (-b - 2) * Real.exp (-b * x⁻¹)
def flux (b x : ℝ) : ℝ := (normalizer b / b) * x ^ (-b) * Real.exp (-b * x⁻¹)

theorem normalizer_pos {b : ℝ} (hb : 0 < b) : 0 < normalizer b :=
  div_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by linarith))

theorem density_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) : 0 < density b x :=
  mul_pos (mul_pos (normalizer_pos hb) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

theorem density_measurable (b : ℝ) : Measurable (density b) := by
  unfold density
  fun_prop

theorem density_continuousOn (b : ℝ) : ContinuousOn (density b) (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const x (-b - 2) (Or.inl hx0.ne'))).mul
    (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (hasDerivAt_inv hx0.ne').continuousAt))

theorem integral_density {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), density b x) = 1 := by
  have he : (fun x => density b x) = fun x => normalizer b *
      (x ^ (-(b + 1) - 1) * Real.exp (-b * x⁻¹)) := by
    funext x
    unfold density
    rw [show -(b + 1) - 1 = -b - 2 by ring]
    ring
  rw [he, integral_const_mul, integral_inverse_kernel (by linarith) hb,
    Real.div_rpow zero_le_one hb.le, Real.one_rpow]
  unfold normalizer
  field_simp [(Real.rpow_pos_of_pos hb (b + 1)).ne', (Real.Gamma_pos_of_pos (by linarith : 0 < b + 1)).ne']

theorem integrableOn_density {b : ℝ} (hb : 0 < b) : IntegrableOn (density b) (Ioi 0) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_density hb]; exact one_ne_zero)

theorem firstMoment_integrand {b x : ℝ} (hx : 0 < x) :
    x * density b x = normalizer b * (x ^ (-b - 1) * Real.exp (-b * x⁻¹)) := by
  have hp : x ^ (-b - 1) = x ^ (-b - 2) * x := by
    simpa only [show (-b - 2) + 1 = -b - 1 by ring] using Real.rpow_add_one hx.ne' (-b - 2)
  rw [hp]
  unfold density
  ring

theorem integral_firstMoment {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (0 : ℝ), x * density b x) = 1 := by
  have he : (∫ x in Ioi (0 : ℝ), x * density b x) =
      normalizer b * ∫ x in Ioi (0 : ℝ), x ^ (-b - 1) * Real.exp (-b * x⁻¹) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => firstMoment_integrand hx)
  rw [he, integral_inverse_kernel hb hb, Real.div_rpow zero_le_one hb.le, Real.one_rpow]
  unfold normalizer
  rw [Real.Gamma_add_one hb.ne', Real.rpow_add_one hb.ne']
  field_simp [hb.ne', (Real.Gamma_pos_of_pos hb).ne', (Real.rpow_pos_of_pos hb b).ne']

theorem integrableOn_firstMoment {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x => x * density b x) (Ioi 0) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_firstMoment hb]; exact one_ne_zero)

/-- An actual positive probability-density input to the general scalar
geometry, with its mean obtained from the integral rather than assumed. -/
def candidate {b : ℝ} (hb : 0 < b) : RecurrentDensityGeometry.Density where
  f := density b
  continuous := density_continuousOn b
  positive := fun _ hx => density_pos hb hx
  integrable := integrableOn_density hb
  firstMoment_integrable := integrableOn_firstMoment hb
  mass := integral_density hb

theorem candidate_mean {b : ℝ} (hb : 0 < b) : (candidate hb).mean = 1 :=
  integral_firstMoment hb

theorem flux_pos {b x : ℝ} (hb : 0 < b) (hx : 0 < x) : 0 < flux b x :=
  mul_pos (mul_pos (div_pos (normalizer_pos hb) hb) (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

theorem flux_eq_secondOrder {b x : ℝ} (hx : 0 < x) :
    flux b x = (1 / b) * x ^ 2 * density b x := by
  have hp : x ^ 2 * x ^ (-b - 2) = x ^ (-b) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    congr 1
    ring
  unfold flux density
  rw [show 1 / b * x ^ 2 * (normalizer b * x ^ (-b - 2) * Real.exp (-b * x⁻¹)) =
    (normalizer b / b) * (x ^ 2 * x ^ (-b - 2)) * Real.exp (-b * x⁻¹) by ring, hp]

theorem flux_hasDerivAt {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (flux b) ((1 - x) * density b x) x := by
  have hp := Real.hasDerivAt_rpow_const (p := -b) (Or.inl hx.ne')
  have he := ((hasDerivAt_inv hx.ne').const_mul (-b)).exp
  have hd := (hp.mul he).const_mul (normalizer b / b)
  have hpow : x ^ (-b - 1) = x ^ (-b - 2) * x := by
    simpa only [show (-b - 2) + 1 = -b - 1 by ring] using Real.rpow_add_one hx.ne' (-b - 2)
  have hpow2 : x ^ (-b) = x ^ (-b - 2) * x ^ 2 := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]
    congr 1
    ring
  convert hd using 1
  · funext y
    unfold flux
    dsimp only [Pi.mul_apply]
    ring
  · unfold density
    rw [hpow, hpow2]
    field_simp [hb.ne', hx.ne']
    ring

theorem flux_tendsto_atTop {b : ℝ} (hb : 0 < b) : Tendsto (flux b) atTop (𝓝 0) := by
  have hp := tendsto_rpow_neg_atTop hb
  have he : Tendsto (fun x : ℝ => Real.exp (-b * x⁻¹)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have hh := (hp.mul he).const_mul (normalizer b / b)
  have heq : flux b = fun x : ℝ => normalizer b / b * (x ^ (-b) * Real.exp (-b * x⁻¹)) := by
    funext x
    unfold flux
    ring
  rw [heq]
  simpa only [zero_mul, mul_zero] using hh

theorem flux_tendsto_zero {b : ℝ} (hb : 0 < b) : Tendsto (flux b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b b hb).comp
    tendsto_inv_nhdsGT_zero).const_mul (normalizer b / b)
  have he : flux b = fun x : ℝ => normalizer b / b * ((x⁻¹) ^ b * Real.exp (-b * x⁻¹)) := by
    funext x
    rw [flux, Real.rpow_neg_eq_inv_rpow]
    ring
  rw [he]
  simpa only [Function.comp_def, mul_zero] using hh

theorem garch_flux_eq {sigma x : ℝ} (hsigma : sigma ≠ 0) (hx : 0 < x) :
    flux (2 / sigma ^ 2) x = (sigma ^ 2 / 2) * x ^ 2 * density (2 / sigma ^ 2) x := by
  rw [flux_eq_secondOrder hx]
  field_simp [hsigma]

end ItoPort.InverseGammaDensity
end
