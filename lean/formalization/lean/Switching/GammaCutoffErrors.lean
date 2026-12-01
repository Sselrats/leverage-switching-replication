import Switching.SmoothCutoff
import Switching.GammaLyapunov
import Switching.BiasRegularity

/-!
# Vanishing generator errors for the actual smooth cutoffs

The concrete cutoffs have uniformly bounded weighted derivatives. For a
bias with linear growth and bounded first derivative, the product error
is dominated by a constant times `1 + x + 1/x`. The explicit Gamma law
has all three required moments when `F > 1`. Dominated convergence proves
that the errors vanish in L1, also for any measure below that law.

The final wrappers discharge the bias bounds for the actual shifted
integral values. This file proves an analytic error estimate, not the
admissibility of compact test functions, mollification, or a stochastic
Itô or occupation identity.
-/

noncomputable section

namespace Switching.GammaCutoffErrors

open Set Filter MeasureTheory
open scoped Topology

/-- The extra terms in the CIR generator product rule, using the actual
first and second derivatives of the constructed smooth cutoff. -/
def productError (F : ℝ) (h : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  h x * GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x +
    2 * (x / F) * deriv (SmoothCutoff.cutoff N) x * deriv h x

theorem productError_continuous (F : ℝ) (h : ℝ → ℝ) (N : ℕ)
    (hh : Continuous h) (hdh : Continuous (deriv h)) :
    Continuous (productError F h N) := by
  have hc : Continuous (deriv (SmoothCutoff.cutoff N)) :=
    (SmoothCutoff.cutoff_smooth N (n := 1)).continuous_deriv le_rfl
  have hcc : Continuous (deriv (deriv (SmoothCutoff.cutoff N))) :=
    ((SmoothCutoff.cutoff_smooth N (n := 2)).deriv').continuous_deriv le_rfl
  exact (hh.mul (((continuous_const.sub continuous_id).mul hc).add
    ((continuous_id.div_const F).mul hcc))).add
      (((continuous_const.mul (continuous_id.div_const F)).mul hc).mul hdh)

/-- On each positive state both cutoff derivatives eventually vanish. -/
theorem productError_eventually_zero (F : ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N in atTop, productError F h N x = 0 := by
  filter_upwards [SmoothCutoff.eventually_derivatives_zero hx] with N hN
  simp [productError, GeneratorIdentity.generator, hN.1, hN.2]

theorem productError_tendsto (F : ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N => productError F h N x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [productError_eventually_zero F h hx] with N hN
  exact hN.symm

/-- The weighted cutoff derivative bounds control its actual generator. -/
theorem cutoff_generator_abs_le {F C x : ℝ} (hF : 1 < F)
    (N : ℕ) (hx : 0 < x)
    (hd : |x * deriv (SmoothCutoff.cutoff N) x| ≤ C)
    (hdd : |x ^ 2 * deriv (deriv (SmoothCutoff.cutoff N)) x| ≤ C) :
    |GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x| ≤ C + 2 * C / x := by
  have hd' : x * |deriv (SmoothCutoff.cutoff N) x| ≤ C := by
    simpa only [abs_mul, abs_of_pos hx] using hd
  have hdd' : x ^ 2 * |deriv (deriv (SmoothCutoff.cutoff N)) x| ≤ C := by
    simpa only [abs_mul, abs_of_nonneg (sq_nonneg x)] using hdd
  have hdq : |deriv (SmoothCutoff.cutoff N) x| ≤ C / x :=
    (le_div_iff₀ hx).2 (by nlinarith)
  have hddq : x * |deriv (deriv (SmoothCutoff.cutoff N)) x| ≤ C / x :=
    (le_div_iff₀ hx).2 (by nlinarith)
  have hratio : |x / F| ≤ x := by
    rw [abs_of_pos (div_pos hx (by linarith))]
    exact div_le_self hx.le hF.le
  have hdiff : |1 - x| ≤ 1 + x := by
    simpa only [abs_one, abs_of_pos hx] using abs_sub 1 x
  have hupper : |GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x| ≤
      (1 + x) * |deriv (SmoothCutoff.cutoff N) x| +
        x * |deriv (deriv (SmoothCutoff.cutoff N)) x| := by
    unfold GeneratorIdentity.generator
    exact (abs_add_le _ _).trans (by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)))
  rw [show 2 * C / x = 2 * (C / x) by ring]
  nlinarith

/-- A single explicit integrable weight controls every product error. -/
theorem productError_abs_le {F K C x : ℝ} (h : ℝ → ℝ) (hF : 1 < F)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (N : ℕ) (hx : 0 < x)
    (hh : |h x| ≤ K * (1 + x)) (hdh : |deriv h x| ≤ K)
    (hd : |x * deriv (SmoothCutoff.cutoff N) x| ≤ C)
    (hdd : |x ^ 2 * deriv (deriv (SmoothCutoff.cutoff N)) x| ≤ C) :
    |productError F h N x| ≤ 5 * K * C * (1 + x + x⁻¹) := by
  have hgen := cutoff_generator_abs_le hF N hx hd hdd
  have hmain : |h x * GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x| ≤
      K * (1 + x) * (C + 2 * C / x) := by
    rw [abs_mul]
    exact mul_le_mul hh hgen (abs_nonneg _) (by positivity)
  have hd' : x * |deriv (SmoothCutoff.cutoff N) x| ≤ C := by
    simpa only [abs_mul, abs_of_pos hx] using hd
  have hratio : |x / F| ≤ x := by
    rw [abs_of_pos (div_pos hx (by linarith))]
    exact div_le_self hx.le hF.le
  have hcross : |2 * (x / F) * deriv (SmoothCutoff.cutoff N) x * deriv h x| ≤ 2 * C * K := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha : 2 * |x / F| * |deriv (SmoothCutoff.cutoff N) x| ≤ 2 * C := by
      have := mul_le_mul_of_nonneg_right hratio (abs_nonneg (deriv (SmoothCutoff.cutoff N) x))
      nlinarith
    exact mul_le_mul ha hdh (abs_nonneg _) (by positivity)
  have halgebra : K * (1 + x) * (C + 2 * C / x) + 2 * C * K =
      K * C * (x + 5 + 2 * x⁻¹) := by
    field_simp
    ring
  have hweight : x + 5 + 2 * x⁻¹ ≤ 5 * (1 + x + x⁻¹) := by
    have := inv_pos.mpr hx
    linarith
  calc
    |productError F h N x| ≤ K * (1 + x) * (C + 2 * C / x) + 2 * C * K :=
      (abs_add_le _ _).trans (add_le_add hmain hcross)
    _ = K * C * (x + 5 + 2 * x⁻¹) := halgebra
    _ ≤ K * C * (5 * (1 + x + x⁻¹)) :=
      mul_le_mul_of_nonneg_left hweight (mul_nonneg hK hC)
    _ = 5 * K * C * (1 + x + x⁻¹) := by ring

theorem ae_pos_of_le_law {F : ℝ} {μ : Measure ℝ} (hμ : μ ≤ GammaMeasure.law F) :
    ∀ᵐ x ∂μ, 0 < x := by
  have hpos : ∀ᵐ x ∂GammaMeasure.law F, 0 < x := by
    rw [ae_iff]
    simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using GammaMeasure.law_nonpositive F
  exact ae_mono hμ hpos

theorem weight_integrable {F : ℝ} (hF : 1 < F) {μ : Measure ℝ}
    (hμ : μ ≤ GammaMeasure.law F) :
    Integrable (fun x : ℝ => 1 + x + x⁻¹) μ := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hi : Integrable (fun x : ℝ => 1 + x + x⁻¹) (GammaMeasure.law F) :=
    ((integrable_const 1).add (GammaMeasure.integrable_id_law hF)).add
      (GammaLyapunov.integrable_inv hF)
  exact hi.mono_measure hμ

/-- All measurability and moment requirements for the error integral are
proved from C1 regularity and domination by the explicit Gamma law. -/
theorem productError_integrable {F K : ℝ} {μ : Measure ℝ} (h : ℝ → ℝ)
    (hF : 1 < F) (hK : 0 ≤ K) (hμ : μ ≤ GammaMeasure.law F)
    (hh : Continuous h) (hdh : Continuous (deriv h))
    (hgrowth : ∀ x, 0 < x → |h x| ≤ K * (1 + x))
    (hderiv : ∀ x, 0 < x → |deriv h x| ≤ K) (N : ℕ) :
    Integrable (productError F h N) μ := by
  obtain ⟨C, hC, hd, hdd⟩ := SmoothCutoff.exists_weighted_derivative_bound
  apply ((weight_integrable hF hμ).const_mul (5 * K * C)).mono'
    (productError_continuous F h N hh hdh).aestronglyMeasurable
  filter_upwards [ae_pos_of_le_law hμ] with x hx
  simpa only [Real.norm_eq_abs] using
    productError_abs_le h hF hK hC N hx (hgrowth x hx) (hderiv x hx) (hd N x) (hdd N x)

/-- The actual cutoff product errors vanish in L1. No convergence assumption
on these errors is supplied to this theorem. -/
theorem tendsto_integral_abs_productError {F K : ℝ} {μ : Measure ℝ} (h : ℝ → ℝ)
    (hF : 1 < F) (hK : 0 ≤ K) (hμ : μ ≤ GammaMeasure.law F)
    (hh : Continuous h) (hdh : Continuous (deriv h))
    (hgrowth : ∀ x, 0 < x → |h x| ≤ K * (1 + x))
    (hderiv : ∀ x, 0 < x → |deriv h x| ≤ K) :
    Tendsto (fun N => ∫ x, |productError F h N x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hd, hdd⟩ := SmoothCutoff.exists_weighted_derivative_bound
  have hz : (∫ _ : ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun x => 5 * K * C * (1 + x + x⁻¹))
    (fun N => (productError_continuous F h N hh hdh).abs.aestronglyMeasurable)
    ((weight_integrable hF hμ).const_mul (5 * K * C))
  · intro N
    filter_upwards [ae_pos_of_le_law hμ] with x hx
    simpa only [Real.norm_eq_abs, abs_abs] using
      productError_abs_le h hF hK hC N hx (hgrowth x hx) (hderiv x hx) (hd N x) (hdd N x)
  · filter_upwards [ae_pos_of_le_law hμ] with x hx
    simpa only [abs_zero] using (productError_tendsto F h hx).abs

theorem tendsto_integral_productError {F K : ℝ} {μ : Measure ℝ} (h : ℝ → ℝ)
    (hF : 1 < F) (hK : 0 ≤ K) (hμ : μ ≤ GammaMeasure.law F)
    (hh : Continuous h) (hdh : Continuous (deriv h))
    (hgrowth : ∀ x, 0 < x → |h x| ≤ K * (1 + x))
    (hderiv : ∀ x, 0 < x → |deriv h x| ≤ K) :
    Tendsto (fun N => ∫ x, productError F h N x ∂μ) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (tendsto_integral_abs_productError h hF hK hμ hh hdh hgrowth hderiv)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (productError F h N)

/-- The already verified integral bias satisfies both bounds with the
single constant `slopeBound + |shift|`. -/
theorem shifted_value_bounds {F eta a b : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (c : ℝ) :
    (∀ x, 0 < x → |GeneratorIdentity.value F eta a b x + c| ≤
      (BiasRegularity.slopeBound eta a b + |c|) * (1 + x)) ∧
    (∀ x, 0 < x → |deriv (fun y => GeneratorIdentity.value F eta a b y + c) x| ≤
      BiasRegularity.slopeBound eta a b + |c|) := by
  have hS := BiasRegularity.slopeBound_nonneg heta hab
  constructor
  · intro x hx
    have hg := BiasRegularity.shifted_value_linear_growth hF heta hab hm hx.le c
    nlinarith [mul_nonneg (abs_nonneg c) hx.le, abs_nonneg c]
  · intro x hx
    rw [deriv_add_const']
    exact (BiasRegularity.value_deriv_abs_le hF heta hab hm hx.le).trans
      (le_add_of_nonneg_right (abs_nonneg c))

/-- Integrability for the actual shifted values, with no separately assumed
growth or derivative bound. -/
theorem shifted_value_productError_integrable {F eta a b : ℝ} {μ : Measure ℝ}
    (hF : 1 < F) (heta : 0 ≤ eta) (hab : a ≤ b)
    (hm : a = b ∨ eta ≤ (a + b) / 2) (hμ : μ ≤ GammaMeasure.law F) (c : ℝ) (N : ℕ) :
    Integrable (productError F (fun x => GeneratorIdentity.value F eta a b x + c) N) μ := by
  have hreg := GeneratorIntegrability.shifted_value_C1 hF eta a b c
  obtain ⟨hg, hd⟩ := shifted_value_bounds hF heta hab hm c
  exact productError_integrable _ hF
    (add_nonneg (BiasRegularity.slopeBound_nonneg heta hab) (abs_nonneg c))
    hμ hreg.1.continuous hreg.2 hg hd N

/-- L1 disappearance of the concrete cutoff errors for the concrete bias. -/
theorem shifted_value_productError_tendsto_L1 {F eta a b : ℝ} {μ : Measure ℝ}
    (hF : 1 < F) (heta : 0 ≤ eta) (hab : a ≤ b)
    (hm : a = b ∨ eta ≤ (a + b) / 2) (hμ : μ ≤ GammaMeasure.law F) (c : ℝ) :
    Tendsto (fun N => ∫ x,
      |productError F (fun y => GeneratorIdentity.value F eta a b y + c) N x| ∂μ)
        atTop (𝓝 0) := by
  have hreg := GeneratorIntegrability.shifted_value_C1 hF eta a b c
  obtain ⟨hg, hd⟩ := shifted_value_bounds hF heta hab hm c
  exact tendsto_integral_abs_productError _ hF
    (add_nonneg (BiasRegularity.slopeBound_nonneg heta hab) (abs_nonneg c))
    hμ hreg.1.continuous hreg.2 hg hd

theorem shifted_value_productError_tendsto {F eta a b : ℝ} {μ : Measure ℝ}
    (hF : 1 < F) (heta : 0 ≤ eta) (hab : a ≤ b)
    (hm : a = b ∨ eta ≤ (a + b) / 2) (hμ : μ ≤ GammaMeasure.law F) (c : ℝ) :
    Tendsto (fun N => ∫ x,
      productError F (fun y => GeneratorIdentity.value F eta a b y + c) N x ∂μ)
        atTop (𝓝 0) := by
  have hreg := GeneratorIntegrability.shifted_value_C1 hF eta a b c
  obtain ⟨hg, hd⟩ := shifted_value_bounds hF heta hab hm c
  exact tendsto_integral_productError _ hF
    (add_nonneg (BiasRegularity.slopeBound_nonneg heta hab) (abs_nonneg c))
    hμ hreg.1.continuous hreg.2 hg hd

end Switching.GammaCutoffErrors

end
