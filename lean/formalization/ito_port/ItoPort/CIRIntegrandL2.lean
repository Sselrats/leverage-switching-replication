import MathFin.Foundations.ItoIntegralCLM

/-!
# Finite-horizon square integrability of CIR-shaped stochastic integrands

These are analytic statements about an actual product measure and the function
`H * sqrt (2 * X / F)`. No SDE solution, predictability, stochastic integral
identity, or moment estimate for a CIR solution is assumed to have been proved.
The extended-moment version genuinely derives integrability by Tonelli. The
real-moment version explicitly requires integrable time slices: a bound on a
totalized Bochner integral alone would not imply integrability.
-/

noncomputable section

namespace ItoPort.CIRIntegrandL2

open MeasureTheory Set
open scoped ENNReal NNReal

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- The CIR diffusion coefficient multiplied by a test-function derivative. -/
def integrand (F : ℝ) (H X : α → ℝ) (z : α) : ℝ :=
  H z * Real.sqrt (2 * X z / F)

theorem integrand_aestronglyMeasurable {ν : Measure α} {F : ℝ} {H X : α → ℝ}
    (hH : AEStronglyMeasurable H ν) (hX : AEStronglyMeasurable X ν) :
    AEStronglyMeasurable (integrand F H X) ν :=
  (hH.aemeasurable.mul ((hX.aemeasurable.const_mul 2).div_const F).sqrt).aestronglyMeasurable

omit [MeasurableSpace α] in
theorem integrand_sq {F : ℝ} {H X : α → ℝ} (hF : 0 < F) {z : α}
    (hX : 0 ≤ X z) :
    integrand F H X z ^ 2 = (2 / F) * H z ^ 2 * X z := by
  rw [integrand, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hX) hF.le)]
  ring

omit [MeasurableSpace α] in
theorem integrand_sq_le {F K : ℝ} {H X : α → ℝ} (hF : 0 < F) (hK : 0 ≤ K)
    {z : α} (hX : 0 ≤ X z) (hH : |H z| ≤ K) :
    integrand F H X z ^ 2 ≤ (2 * K ^ 2 / F) * X z := by
  rw [integrand_sq hF hX]
  have hs : H z ^ 2 ≤ K ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (H z)) hK).mpr hH
  calc
    (2 / F) * H z ^ 2 * X z ≤ (2 / F) * K ^ 2 * X z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (div_nonneg (by norm_num) hF.le)) hX
    _ = (2 * K ^ 2 / F) * X z := by ring

/-- Product integrability of the state and boundedness of the multiplier imply
actual `L²` membership; the measure need not be finite. -/
theorem memLp_integrand {ν : Measure α} {F K : ℝ} {H X : α → ℝ}
    (hF : 0 < F) (hK : 0 ≤ K) (hX : Integrable X ν)
    (hH : AEStronglyMeasurable H ν) (hXnonneg : ∀ᵐ z ∂ν, 0 ≤ X z)
    (hHbound : ∀ᵐ z ∂ν, |H z| ≤ K) : MemLp (integrand F H X) 2 ν := by
  have hm := integrand_aestronglyMeasurable (F := F) hH hX.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine (hX.const_mul (2 * K ^ 2 / F)).mono' (hm.pow 2) ?_
  filter_upwards [hXnonneg, hHbound] with z hz hHz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact integrand_sq_le hF hK hz hHz

theorem integral_integrand_sq_le {ν : Measure α} {F K : ℝ} {H X : α → ℝ}
    (hF : 0 < F) (hK : 0 ≤ K) (hX : Integrable X ν)
    (hH : AEStronglyMeasurable H ν) (hXnonneg : ∀ᵐ z ∂ν, 0 ≤ X z)
    (hHbound : ∀ᵐ z ∂ν, |H z| ≤ K) :
    ∫ z, integrand F H X z ^ 2 ∂ν ≤ (2 * K ^ 2 / F) * ∫ z, X z ∂ν := by
  rw [← integral_const_mul]
  apply integral_mono_ae (memLp_integrand hF hK hX hH hXnonneg hHbound).integrable_sq
    (hX.const_mul _)
  filter_upwards [hXnonneg, hHbound] with z hz hHz
  exact integrand_sq_le hF hK hz hHz

/-- Tonelli converts a uniformly finite extended first moment into actual
integrability on any finite time measure. -/
theorem integrable_prod_of_lintegral_bound {ν : Measure α} [IsFiniteMeasure ν]
    {μ : Measure Ω} [SFinite μ] {X : α × Ω → ℝ} {C : ℝ}
    (hX : Measurable X) (hXnonneg : ∀ᵐ z ∂ν.prod μ, 0 ≤ X z)
    (hbound : ∀ᵐ t ∂ν, ∫⁻ ω, ENNReal.ofReal (X (t, ω)) ∂μ ≤ ENNReal.ofReal C) :
    Integrable X (ν.prod μ) := by
  refine ⟨hX.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hXnonneg]
  rw [lintegral_prod _ (hX.ennreal_ofReal.aemeasurable)]
  calc
    ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (X (t, ω)) ∂μ ∂ν ≤ ∫⁻ _, ENNReal.ofReal C ∂ν :=
      lintegral_mono_ae hbound
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)

/-- Real first-moment bounds require genuinely integrable slices, not just a
bound on the totalized real integral. -/
theorem integrable_prod_of_integral_bound {ν : Measure α} [IsFiniteMeasure ν]
    {μ : Measure Ω} [SFinite μ] {X : α × Ω → ℝ} {C : ℝ}
    (hX : Measurable X) (hXnonneg : ∀ᵐ z ∂ν.prod μ, 0 ≤ X z)
    (hslice : ∀ᵐ t ∂ν, Integrable (fun ω => X (t, ω)) μ)
    (hbound : ∀ᵐ t ∂ν, ∫ ω, X (t, ω) ∂μ ≤ C) : Integrable X (ν.prod μ) := by
  apply integrable_prod_of_lintegral_bound hX hXnonneg
  filter_upwards [hslice, hbound, Measure.ae_ae_of_ae_prod hXnonneg] with t ht hb hn
  rw [← ofReal_integral_eq_lintegral_ofReal ht hn]
  exact ENNReal.ofReal_le_ofReal hb

abbrev source (μ : Measure Ω) (T : ℝ≥0) : Measure (ℝ≥0 × Ω) :=
  (MathFin.ItoIntegralCLM.timeMeasure_T T).prod μ

theorem ae_time_mem (T : ℝ≥0) :
    ∀ᵐ t ∂MathFin.ItoIntegralCLM.timeMeasure_T T, t ∈ Ioc 0 T :=
  ae_restrict_mem measurableSet_Ioc

theorem ae_source_nonneg {μ : Measure Ω} [SFinite μ] {T : ℝ≥0}
    {X : ℝ≥0 × Ω → ℝ} (hX : Measurable X)
    (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ ω, 0 ≤ X (t, ω)) :
    ∀ᵐ z ∂source μ T, 0 ≤ X z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hX)).mpr
  filter_upwards [ae_time_mem T] with t ht
  exact ae_of_all _ (hXnonneg t ht)

/-- Marginal almost-sure positivity is enough; no alteration of null paths
or change of the process's filtration is necessary. -/
theorem ae_source_nonneg_of_ae {μ : Measure Ω} [SFinite μ] {T : ℝ≥0}
    {X : ℝ≥0 × Ω → ℝ} (hX : Measurable X)
    (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂μ, 0 ≤ X (t, ω)) :
    ∀ᵐ z ∂source μ T, 0 ≤ X z := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hX)).mpr
  filter_upwards [ae_time_mem T] with t ht
  exact hXnonneg t ht

theorem integrable_source_of_integral_bound_ae {μ : Measure Ω} [SFinite μ]
    {T : ℝ≥0} {X : ℝ≥0 × Ω → ℝ} {C : ℝ}
    (hX : Measurable X) (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ᵐ ω ∂μ, 0 ≤ X (t, ω))
    (hslice : ∀ t ∈ Ioc 0 T, Integrable (fun ω => X (t, ω)) μ)
    (hbound : ∀ t ∈ Ioc 0 T, ∫ ω, X (t, ω) ∂μ ≤ C) :
    Integrable X (source μ T) := by
  apply integrable_prod_of_integral_bound hX
  · exact ae_source_nonneg_of_ae hX hXnonneg
  · filter_upwards [ae_time_mem T] with t ht
    exact hslice t ht
  · filter_upwards [ae_time_mem T] with t ht
    exact hbound t ht

theorem integrable_source_of_lintegral_bound {μ : Measure Ω} [SFinite μ]
    {T : ℝ≥0} {X : ℝ≥0 × Ω → ℝ} {C : ℝ}
    (hX : Measurable X) (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ ω, 0 ≤ X (t, ω))
    (hbound : ∀ t ∈ Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (X (t, ω)) ∂μ ≤ ENNReal.ofReal C) :
    Integrable X (source μ T) := by
  apply integrable_prod_of_lintegral_bound hX
  · exact ae_source_nonneg hX hXnonneg
  · filter_upwards [ae_time_mem T] with t ht
    exact hbound t ht

theorem integrable_source_of_integral_bound {μ : Measure Ω} [SFinite μ]
    {T : ℝ≥0} {X : ℝ≥0 × Ω → ℝ} {C : ℝ}
    (hX : Measurable X) (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ ω, 0 ≤ X (t, ω))
    (hslice : ∀ t ∈ Ioc 0 T, Integrable (fun ω => X (t, ω)) μ)
    (hbound : ∀ t ∈ Ioc 0 T, ∫ ω, X (t, ω) ∂μ ≤ C) :
    Integrable X (source μ T) := by
  apply integrable_prod_of_integral_bound hX
  · exact ae_source_nonneg hX hXnonneg
  · filter_upwards [ae_time_mem T] with t ht
    exact hslice t ht
  · filter_upwards [ae_time_mem T] with t ht
    exact hbound t ht

/-- Fubini on the exact time measure used by the imported Itô integral. -/
theorem integral_source_eq {μ : Measure Ω} [SFinite μ] {T : ℝ≥0}
    {X : ℝ≥0 × Ω → ℝ} (hX : Integrable X (source μ T)) :
    ∫ z, X z ∂source μ T =
      ∫ t, ∫ ω, X (t, ω) ∂μ ∂MathFin.ItoIntegralCLM.timeMeasure_T T :=
  integral_prod X hX

theorem integral_source_le {μ : Measure Ω} [SFinite μ] {T : ℝ≥0}
    {X : ℝ≥0 × Ω → ℝ} {C : ℝ} (hX : Integrable X (source μ T))
    (hbound : ∀ t ∈ Ioc 0 T, ∫ ω, X (t, ω) ∂μ ≤ C) :
    ∫ z, X z ∂source μ T ≤ C * T := by
  rw [integral_source_eq hX]
  calc
    ∫ t, ∫ ω, X (t, ω) ∂μ ∂MathFin.ItoIntegralCLM.timeMeasure_T T ≤
        ∫ _, C ∂MathFin.ItoIntegralCLM.timeMeasure_T T := by
      apply integral_mono_ae hX.integral_prod_left (integrable_const C)
      filter_upwards [ae_time_mem T] with t ht
      exact hbound t ht
    _ = C * T := by
      simp [integral_const, Measure.real_def, MathFin.ItoIntegralCLM.timeMeasure_T,
        MathFin.ItoIntegralL2.timeMeasure_Ioc, mul_comm]

theorem memLp_source_of_lintegral_bound {μ : Measure Ω} [SFinite μ]
    {T : ℝ≥0} {F K C : ℝ} {H X : ℝ≥0 × Ω → ℝ}
    (hF : 0 < F) (hK : 0 ≤ K) (hX : Measurable X)
    (hH : AEStronglyMeasurable H (source μ T))
    (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ ω, 0 ≤ X (t, ω))
    (hbound : ∀ t ∈ Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (X (t, ω)) ∂μ ≤ ENNReal.ofReal C)
    (hHbound : ∀ᵐ z ∂source μ T, |H z| ≤ K) :
    MemLp (integrand F H X) 2 (source μ T) :=
  memLp_integrand hF hK (integrable_source_of_lintegral_bound hX hXnonneg hbound)
    hH (ae_source_nonneg hX hXnonneg) hHbound

theorem memLp_source_of_integral_bound {μ : Measure Ω} [SFinite μ]
    {T : ℝ≥0} {F K C : ℝ} {H X : ℝ≥0 × Ω → ℝ}
    (hF : 0 < F) (hK : 0 ≤ K) (hX : Measurable X)
    (hH : AEStronglyMeasurable H (source μ T))
    (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ ω, 0 ≤ X (t, ω))
    (hslice : ∀ t ∈ Ioc 0 T, Integrable (fun ω => X (t, ω)) μ)
    (hbound : ∀ t ∈ Ioc 0 T, ∫ ω, X (t, ω) ∂μ ≤ C)
    (hHbound : ∀ᵐ z ∂source μ T, |H z| ≤ K) :
    MemLp (integrand F H X) 2 (source μ T) :=
  memLp_integrand hF hK (integrable_source_of_integral_bound hX hXnonneg hslice hbound)
    hH (ae_source_nonneg hX hXnonneg) hHbound

theorem integral_integrand_sq_le_time_bound {μ : Measure Ω} [SFinite μ]
    {T : ℝ≥0} {F K C : ℝ} {H X : ℝ≥0 × Ω → ℝ}
    (hF : 0 < F) (hK : 0 ≤ K) (hX : Measurable X)
    (hH : AEStronglyMeasurable H (source μ T))
    (hXnonneg : ∀ t ∈ Ioc 0 T, ∀ ω, 0 ≤ X (t, ω))
    (hslice : ∀ t ∈ Ioc 0 T, Integrable (fun ω => X (t, ω)) μ)
    (hbound : ∀ t ∈ Ioc 0 T, ∫ ω, X (t, ω) ∂μ ≤ C)
    (hHbound : ∀ᵐ z ∂source μ T, |H z| ≤ K) :
    ∫ z, integrand F H X z ^ 2 ∂source μ T ≤ (2 * K ^ 2 / F) * (C * T) := by
  have hint := integrable_source_of_integral_bound hX hXnonneg hslice hbound
  exact (integral_integrand_sq_le hF hK hint hH
    (ae_source_nonneg hX hXnonneg) hHbound).trans
      (mul_le_mul_of_nonneg_left (integral_source_le hint hbound)
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg K)) hF.le))

end ItoPort.CIRIntegrandL2
