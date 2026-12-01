import Switching.CompactBalanceLimit
import Switching.GammaCutoffErrors

/-!
# Cutoff removal for an arbitrary finite measure on the positive half-line

A bounded C2 function with bounded derivative which vanishes near zero can
be used in the compact-test stationary equation whenever its actual
generator is integrable. The explicit cutoff product errors are dominated
by a constant and converge to zero in L1. Thus no Gamma marginal, density,
or moment assumption on the measure is needed.

The stationary equation remains a measure-level assumption for compact C2
tests. No diffusion process or invariant-process interpretation is asserted.
-/

noncomputable section
namespace Switching.FiniteStationaryCutoff
open MeasureTheory Set Filter
open scoped Topology
open GeneratorIdentity

/-- Vanishing near zero removes the singular factor in the cutoff generator bound. -/
theorem productError_abs_le {F B D C δ x : ℝ} (u : ℝ → ℝ)
    (hF : 1 < F) (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hzero : ∀ y, y ≤ δ → u y = 0 ∧ deriv u y = 0)
    (N : ℕ) (hx : 0 < x) (hu : |u x| ≤ B) (hdu : |deriv u x| ≤ D)
    (hd : |x * deriv (SmoothCutoff.cutoff N) x| ≤ C)
    (hdd : |x ^ 2 * deriv (deriv (SmoothCutoff.cutoff N)) x| ≤ C) :
    |GammaCutoffErrors.productError F u N x| ≤ B * (C + 2 * C / δ) + 2 * C * D := by
  by_cases hxδ : x ≤ δ
  · obtain ⟨hu0, hdu0⟩ := hzero x hxδ
    simp only [GammaCutoffErrors.productError, hu0, hdu0, zero_mul, mul_zero, add_zero, abs_zero]
    positivity
  · have hδx : δ ≤ x := (lt_of_not_ge hxδ).le
    have hgen := (GammaCutoffErrors.cutoff_generator_abs_le hF N hx hd hdd).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * C) hδ hδx))
    have hmain : |u x * generator F (SmoothCutoff.cutoff N) x| ≤ B * (C + 2 * C / δ) := by
      rw [abs_mul]
      exact mul_le_mul hu hgen (abs_nonneg _) hB
    have hd' : x * |deriv (SmoothCutoff.cutoff N) x| ≤ C := by
      simpa only [abs_mul, abs_of_pos hx] using hd
    have hratio : |x / F| ≤ x := by
      rw [abs_of_pos (div_pos hx (by linarith))]
      exact div_le_self hx.le hF.le
    have hcross : |2 * (x / F) * deriv (SmoothCutoff.cutoff N) x * deriv u x| ≤ 2 * C * D := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have ha : 2 * |x / F| * |deriv (SmoothCutoff.cutoff N) x| ≤ 2 * C := by
        have := mul_le_mul_of_nonneg_right hratio (abs_nonneg (deriv (SmoothCutoff.cutoff N) x))
        nlinarith
      exact mul_le_mul ha hdu (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (add_le_add hmain hcross)

/-- The error bound is independent of both the state and the cutoff index. -/
theorem exists_productError_bound {F B D δ : ℝ} (u : ℝ → ℝ)
    (hF : 1 < F) (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hzero : ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hu : ∀ x, 0 < x → |u x| ≤ B) (hdu : ∀ x, 0 < x → |deriv u x| ≤ D) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ N x, 0 < x → |GammaCutoffErrors.productError F u N x| ≤ E := by
  obtain ⟨C, hC, hd, hdd⟩ := SmoothCutoff.exists_weighted_derivative_bound
  refine ⟨B * (C + 2 * C / δ) + 2 * C * D, by positivity, ?_⟩
  intro N x hx
  exact productError_abs_le u hF hB hD hC hδ hzero N hx (hu x hx) (hdu x hx) (hd N x) (hdd N x)

theorem productError_integrable {F B D δ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hF : 1 < F) (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hu : Continuous u) (hdu : Continuous (deriv u))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hzero : ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hb : ∀ x, 0 < x → |u x| ≤ B) (hd : ∀ x, 0 < x → |deriv u x| ≤ D) (N : ℕ) :
    Integrable (GammaCutoffErrors.productError F u N) μ := by
  obtain ⟨E, _, hE⟩ := exists_productError_bound u hF hB hD hδ hzero hb hd
  apply (integrable_const E).mono'
    (GammaCutoffErrors.productError_continuous F u N hu hdu).aestronglyMeasurable
  filter_upwards [hpos] with x hx
  simpa only [Real.norm_eq_abs] using hE N x hx

/-- The actual product errors vanish in L1 under a constant dominator. -/
theorem tendsto_integral_abs_productError {F B D δ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hF : 1 < F) (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hu : Continuous u) (hdu : Continuous (deriv u))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hzero : ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hb : ∀ x, 0 < x → |u x| ≤ B) (hd : ∀ x, 0 < x → |deriv u x| ≤ D) :
    Tendsto (fun N => ∫ x, |GammaCutoffErrors.productError F u N x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨E, _, hE⟩ := exists_productError_bound u hF hB hD hδ hzero hb hd
  have hz : (∫ _ : ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => E)
    (fun N => (GammaCutoffErrors.productError_continuous F u N hu hdu).abs.aestronglyMeasurable)
    (integrable_const E)
  · intro N
    filter_upwards [hpos] with x hx
    simpa only [Real.norm_eq_abs, abs_abs] using hE N x hx
  · filter_upwards [hpos] with x hx
    simpa only [abs_zero] using (GammaCutoffErrors.productError_tendsto F u hx).abs

theorem tendsto_integral_productError {F B D δ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hF : 1 < F) (hpos : ∀ᵐ x ∂μ, 0 < x)
    (hu : Continuous u) (hdu : Continuous (deriv u))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hzero : ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hb : ∀ x, 0 < x → |u x| ≤ B) (hd : ∀ x, 0 < x → |deriv u x| ≤ D) :
    Tendsto (fun N => ∫ x, GammaCutoffErrors.productError F u N x ∂μ) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (tendsto_integral_abs_productError u hF hpos hu hdu hB hD hδ hzero hb hd)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (GammaCutoffErrors.productError F u N)

/-- Integrability and convergence for the actual generators of the cutoff tests. -/
theorem generator_cutoff_convergence {F B D δ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hF : 1 < F) (hpos : ∀ᵐ x ∂μ, 0 < x) (hu : ContDiff ℝ 2 u)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hzero : ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hb : ∀ x, 0 < x → |u x| ≤ B) (hd : ∀ x, 0 < x → |deriv u x| ≤ D)
    (hA : Integrable (generator F u) μ) :
    (∀ N, Integrable (generator F (fun y => SmoothCutoff.cutoff N y * u y)) μ) ∧
      Tendsto (fun N => ∫ x, generator F (fun y => SmoothCutoff.cutoff N y * u y) x ∂μ)
        atTop (𝓝 (∫ x, generator F u x ∂μ)) := by
  have hdu := hu.continuous_deriv (by norm_num)
  have hdiff := hu.differentiable (by norm_num)
  have hsecond : ∀ᵐ x ∂μ, DifferentiableAt ℝ (deriv u) x :=
    Eventually.of_forall hu.differentiable_deriv_two
  have hc N : Integrable (fun x => SmoothCutoff.cutoff N x * generator F u x) μ :=
    SwitchingCutoff.cutoff_mul_integrable μ _ _ hA
      (SmoothCutoff.cutoff_smooth N (n := 0)).continuous.aestronglyMeasurable
      (Eventually.of_forall (SmoothCutoff.cutoff_abs_le_one N))
  have he N := productError_integrable u hF hpos hu.continuous hdu hB hD hδ hzero hb hd N
  have hid N :
      (∫ x, generator F (fun y => SmoothCutoff.cutoff N y * u y) x ∂μ) =
      (∫ x, SmoothCutoff.cutoff N x * generator F u x ∂μ) +
        ∫ x, GammaCutoffErrors.productError F u N x ∂μ := by
    rw [integral_congr_ae (CutoffGenerator.cutoff_generator_mul_ae hdiff hsecond N)]
    exact integral_add (hc N) (he N)
  constructor
  · intro N
    exact ((hc N).add (he N)).congr
      (CutoffGenerator.cutoff_generator_mul_ae hdiff hsecond N).symm
  · have hl := SwitchingCutoff.tendsto_integral_cutoff_mul μ (generator F u)
      SmoothCutoff.cutoff hA
      (fun N => (SmoothCutoff.cutoff_smooth N (n := 0)).continuous.aestronglyMeasurable)
      (fun N => Eventually.of_forall (SmoothCutoff.cutoff_abs_le_one N))
      (hpos.mono fun _ hx => SmoothCutoff.tendsto_cutoff hx)
    have he := tendsto_integral_productError u hF hpos hu.continuous hdu hB hD hδ hzero hb hd
    simpa only [add_zero, ← hid] using hl.add he

/-- At a fixed positive state the cutoff is eventually locally one. -/
theorem generator_cutoff_eventually_eq (F : ℝ) (u : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N in atTop, generator F (fun y => SmoothCutoff.cutoff N y * u y) x = generator F u x := by
  filter_upwards [SmoothCutoff.eventually_locally_one hx] with N hN
  have heq : (fun y => SmoothCutoff.cutoff N y * u y) =ᶠ[𝓝 x] u := by
    filter_upwards [hN] with y hy
    simp only [hy, one_mul]
  simp only [generator, heq.deriv_eq, heq.deriv.deriv_eq]

/-- The full generator difference, not just its product-error part, also vanishes in L1. -/
theorem tendsto_integral_abs_generator_sub {F B D δ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hF : 1 < F) (hpos : ∀ᵐ x ∂μ, 0 < x) (hu : ContDiff ℝ 2 u)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hzero : ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hb : ∀ x, 0 < x → |u x| ≤ B) (hd : ∀ x, 0 < x → |deriv u x| ≤ D)
    (hA : Integrable (generator F u) μ) :
    Tendsto (fun N => ∫ x, |generator F (fun y => SmoothCutoff.cutoff N y * u y) x -
      generator F u x| ∂μ) atTop (𝓝 0) := by
  obtain ⟨E, _, hE⟩ := exists_productError_bound u hF hB hD hδ hzero hb hd
  have hz : (∫ _ : ℝ, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun x => |generator F u x| + E)
    (fun N => ((GammaStationarity.generator_continuous F
      ((SmoothCutoff.cutoff_smooth N).mul hu)).sub
        (GammaStationarity.generator_continuous F hu)).abs.aestronglyMeasurable)
    (hA.abs.add (integrable_const E))
  · intro N
    filter_upwards [hpos] with x hx
    have hid : generator F (fun y => SmoothCutoff.cutoff N y * u y) x - generator F u x =
        (SmoothCutoff.cutoff N x - 1) * generator F u x + GammaCutoffErrors.productError F u N x := by
      rw [CutoffGenerator.generator_mul F
        ((SmoothCutoff.cutoff_smooth N (n := 1)).differentiable (by norm_num))
        (hu.differentiable (by norm_num))
        (SmoothCutoff.cutoff_second_hasDerivAt N x).differentiableAt
        (hu.differentiable_deriv_two x)]
      unfold GammaCutoffErrors.productError
      ring
    have hzeta : |SmoothCutoff.cutoff N x - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (SmoothCutoff.cutoff_le_one N x))]
      linarith [SmoothCutoff.cutoff_nonneg N x]
    simp only [Real.norm_eq_abs, abs_abs]
    change |generator F (fun y => SmoothCutoff.cutoff N y * u y) x - generator F u x| ≤ _
    rw [hid]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (hE N x hx)
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hzeta (abs_nonneg (generator F u x))
  · filter_upwards [hpos] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [generator_cutoff_eventually_eq F u hx] with N hN
    change (0 : ℝ) = |generator F (fun y => SmoothCutoff.cutoff N y * u y) x - generator F u x|
    simp only [hN, sub_self, abs_zero]

/-- Compact C2 weak stationarity extends to the supplied bounded Poisson candidate. -/
theorem integral_generator_eq_zero {F B D δ : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hF : 1 < F) (hpos : ∀ᵐ x ∂μ, 0 < x) (hu : ContDiff ℝ 2 u)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hzero : ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hb : ∀ x, 0 < x → |u x| ≤ B) (hd : ∀ x, 0 < x → |deriv u x| ≤ D)
    (hA : Integrable (generator F u) μ)
    (hstationary : ∀ φ : CompactBalance.TestFunction, ∫ x, generator F φ x ∂μ = 0) :
    (∫ x, generator F u x ∂μ) = 0 := by
  have hlim := (generator_cutoff_convergence u hF hpos hu hB hD hδ hzero hb hd hA).2
  have hz N : (∫ x, generator F (fun y => SmoothCutoff.cutoff N y * u y) x ∂μ) = 0 :=
    hstationary (CompactBalanceLimit.cutoffTest N u hu.contDiffOn)
  have hlim0 : Tendsto (fun N => ∫ x, generator F (fun y => SmoothCutoff.cutoff N y * u y) x ∂μ)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  exact tendsto_nhds_unique hlim hlim0

/-- Existential bounds match the concrete compact-source Poisson construction. -/
theorem integral_generator_eq_zero_of_bounded {F : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (u : ℝ → ℝ) (hF : 1 < F) (hpos : ∀ᵐ x ∂μ, 0 < x) (hu : ContDiff ℝ 2 u)
    (hbounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |u x| ≤ B ∧ |deriv u x| ≤ B)
    (hvanish : ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0)
    (hA : Integrable (generator F u) μ)
    (hstationary : ∀ φ : CompactBalance.TestFunction, ∫ x, generator F φ x ∂μ = 0) :
    (∫ x, generator F u x ∂μ) = 0 := by
  obtain ⟨B, hB, hb⟩ := hbounded
  obtain ⟨δ, hδ, hzero⟩ := hvanish
  exact integral_generator_eq_zero u hF hpos hu hB hB hδ hzero
    (fun x _ => (hb x).1) (fun x _ => (hb x).2) hA hstationary

end Switching.FiniteStationaryCutoff
end
