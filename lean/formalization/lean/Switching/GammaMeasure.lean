import Switching.CIRRatio
import Mathlib.Probability.Distributions.Gamma

/-!
# The explicit unit-mean Gamma probability law

The paper's density is the Gamma density with shape `F` and rate `F`.
For `F > 1` we prove its positivity, integrability, total mass one, and
first moment one on the positive half-line. We also construct the actual
measure from this density and identify it with mathlib's `gammaMeasure F F`.

This file proves properties of an explicit probability law. It does not
identify that law as invariant for a CIR stochastic process.
-/

noncomputable section

namespace Switching.GammaMeasure

open MeasureTheory Set Filter
open scoped ENNReal

/-- The explicit real formula, with support restricted when forming the measure. -/
def density (F : ℝ) : ℝ → ℝ := CIRRatio.density (CIRRatio.gammaNormalization F) F

theorem density_pos {F x : ℝ} (hF : 1 < F) (hx : 0 < x) : 0 < density F x := by
  unfold density CIRRatio.density
  exact mul_pos
    (mul_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
      (Real.rpow_pos_of_pos hx _)) (Real.exp_pos _)

theorem density_nonneg {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x) : 0 ≤ density F x := by
  unfold density CIRRatio.density
  exact mul_nonneg
    (mul_nonneg (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF)).le
      (Real.rpow_nonneg hx _)) (Real.exp_pos _).le

theorem density_zero {F : ℝ} (hF : 1 < F) : density F 0 = 0 := by
  simp [density, CIRRatio.density, Real.zero_rpow (show F - 1 ≠ 0 by linarith)]

theorem density_continuous {F : ℝ} (hF : 1 < F) : Continuous (density F) :=
  CIRRatio.density_continuous hF _

theorem density_eq_gammaPDFReal {F x : ℝ} (hx : 0 ≤ x) :
    density F x = ProbabilityTheory.gammaPDFReal F F x := by
  simp only [density, CIRRatio.density, CIRRatio.gammaNormalization,
    ProbabilityTheory.gammaPDFReal, ite_eq_left hx, neg_mul]

/-- Euler's Gamma integral computes the mass with rate exactly equal to shape. -/
theorem integral_density {F : ℝ} (hF : 1 < F) :
    (∫ x in Ioi (0 : ℝ), density F x) = 1 := by
  have hFpos := ThetaKernel.parameter_pos hF
  simp only [density, CIRRatio.density, CIRRatio.gammaNormalization, mul_assoc, neg_mul]
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hFpos hFpos,
    Real.div_rpow zero_le_one hFpos.le, Real.one_rpow]
  field_simp [(Real.Gamma_pos_of_pos hFpos).ne', (Real.rpow_pos_of_pos hFpos F).ne']

/-- The nonzero evaluated integral also proves genuine Bochner integrability. -/
theorem integrableOn_density {F : ℝ} (hF : 1 < F) :
    IntegrableOn (density F) (Ioi 0) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_density hF]; exact one_ne_zero)

theorem firstMoment_integrand {F x : ℝ} (hx : 0 < x) :
    x * density F x =
      CIRRatio.gammaNormalization F * (x ^ F * Real.exp (-(F * x))) := by
  have hp : x ^ F = x ^ (F - 1) * x := by
    simpa only [sub_add_cancel] using Real.rpow_add_one hx.ne' (F - 1)
  rw [hp]
  unfold density CIRRatio.density
  rw [neg_mul]
  ring

/-- `Gamma(F+1)=F*Gamma(F)` gives first moment `F/F=1`. -/
theorem integral_firstMoment {F : ℝ} (hF : 1 < F) :
    (∫ x in Ioi (0 : ℝ), x * density F x) = 1 := by
  have hFpos := ThetaKernel.parameter_pos hF
  have heq : (∫ x in Ioi (0 : ℝ), x * density F x) =
      CIRRatio.gammaNormalization F *
        (∫ x in Ioi (0 : ℝ), x ^ ((F + 1) - 1) * Real.exp (-(F * x))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simpa only [add_sub_cancel_right] using firstMoment_integrand hx
  rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hFpos,
    Real.Gamma_add_one hFpos.ne', Real.div_rpow zero_le_one hFpos.le,
    Real.one_rpow, Real.rpow_add_one hFpos.ne']
  unfold CIRRatio.gammaNormalization
  field_simp [hFpos.ne', (Real.Gamma_pos_of_pos hFpos).ne',
    (Real.rpow_pos_of_pos hFpos F).ne']

theorem integrableOn_firstMoment {F : ℝ} (hF : 1 < F) :
    IntegrableOn (fun x => x * density F x) (Ioi 0) volume :=
  Integrable.of_integral_ne_zero (by rw [integral_firstMoment hF]; exact one_ne_zero)

/-- The actual law is supported on the strictly positive state space. -/
def law (F : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (density F x))

theorem law_eq_gammaMeasure {F : ℝ} (hF : 1 < F) :
    law F = ProbabilityTheory.gammaMeasure F F := by
  unfold law ProbabilityTheory.gammaMeasure
  rw [← withDensity_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : 0 < x
  · simp only [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ProbabilityTheory.gammaPDF,
      ← density_eq_gammaPDFReal hx.le]
  · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
    by_cases hx0 : x = 0
    · subst x
      rw [ProbabilityTheory.gammaPDF, ← density_eq_gammaPDFReal (le_refl 0), density_zero hF]
      simp
    · exact (ProbabilityTheory.gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hx) hx0)).symm

theorem law_isProbabilityMeasure {F : ℝ} (hF : 1 < F) : IsProbabilityMeasure (law F) := by
  rw [law_eq_gammaMeasure hF]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (ThetaKernel.parameter_pos hF) (ThetaKernel.parameter_pos hF)

theorem law_nonpositive (F : ℝ) : law F (Iic 0) = 0 := by
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply measurableSet_Iic]
  simp only [inter_comm (Iic (0 : ℝ)), Ioi_inter_Iic, Ioc_self, measure_empty]

theorem law_positive {F : ℝ} (hF : 1 < F) : law F (Ioi 0) = 1 := by
  have : IsProbabilityMeasure (law F) := law_isProbabilityMeasure hF
  have h := (prob_compl_eq_one_iff (μ := law F) (s := Iic 0) measurableSet_Iic).2
    (law_nonpositive F)
  simpa only [compl_Iic] using h

/-- Integration against the constructed measure has the paper's density formula. -/
theorem integral_law {F : ℝ} (hF : 1 < F) (g : ℝ → ℝ) :
    (∫ x, g x ∂law F) = ∫ x in Ioi (0 : ℝ), g x * density F x := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul
    (density_continuous hF).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (density_nonneg hF hx.le)]
  exact mul_comm _ _

theorem integral_id_law {F : ℝ} (hF : 1 < F) : (∫ x, x ∂law F) = 1 := by
  rw [integral_law hF, integral_firstMoment hF]

theorem integrable_id_law {F : ℝ} (hF : 1 < F) : Integrable (fun x : ℝ => x) (law F) :=
  Integrable.of_integral_ne_zero (by rw [integral_id_law hF]; exact one_ne_zero)

end Switching.GammaMeasure

end
