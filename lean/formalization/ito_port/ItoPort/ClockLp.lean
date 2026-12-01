import ItoPort.BrownianClock
import ItoPort.ClockMeasure
import ItoPort.CIRPredictable

/-! The actual isometric transport of finite-horizon raw predictable L² integrands. -/
noncomputable section
namespace ItoPort.ClockLp
open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure μ]

variable (hBm : ∀ t, Measurable (B t)) (κ : ℝ≥0) (hk : 0 < κ) (T : ℝ≥0)
include hk

omit [IsProbabilityMeasure μ] in
private theorem predictable
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    StronglyMeasurable[(natFiltration (BrownianClock.measurable hBm κ)).predictable]
      (fun z : ℝ≥0 × Ω => Real.sqrt κ * φ (ClockMeasure.map κ z)) :=
  stronglyMeasurable_const.mul ((Lp.stronglyMeasurable φ).comp_measurable
    (BrownianClock.natural_predictable_clock_measurable hBm hk))

private theorem coefficient_memLp
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    MemLp (fun z : ℝ≥0 × Ω => Real.sqrt κ * φ (ClockMeasure.map κ z)) 2
      (trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ)) := by
  change eLpNorm (fun z : ℝ≥0 × Ω => Real.sqrt κ * φ (ClockMeasure.map κ z)) 2
    (((timeMeasure_T T).prod μ).trim
      (natFiltration (BrownianClock.measurable hBm κ)).predictable_le_prod) < ∞
  rw [eLpNorm_trim _ (predictable hBm κ hk T φ)]
  have hs := memLp_of_memLp_trim (natFiltration hBm).predictable_le_prod (Lp.memLp φ)
  have hm : MemLp (⇑φ) 2
      (Measure.map (ClockMeasure.map κ) ((timeMeasure_T T).prod μ)) := by
    rw [ClockMeasure.map_product κ hk T]
    exact hs.smul_measure (ENNReal.inv_ne_top.mpr (by exact_mod_cast hk.ne'))
  exact (hm.comp_of_map (ClockMeasure.measurable_map κ).aemeasurable).const_mul (Real.sqrt κ)

private def transport (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ)) :=
  (coefficient_memLp hBm κ hk T φ).toLp _

private theorem transport_coeFn
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    ⇑(transport hBm κ hk T φ) =ᵐ[trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ)]
      fun z => Real.sqrt κ * φ (ClockMeasure.map κ z) :=
  MemLp.coeFn_toLp _

private theorem raw_ae_comp {f g : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(natFiltration hBm).predictable] f)
    (hg : StronglyMeasurable[(natFiltration hBm).predictable] g)
    (he : f =ᵐ[trimMeasure_T (μ := μ) (κ * T) hBm] g) :
    (f ∘ ClockMeasure.map κ) =ᵐ[trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ)]
      g ∘ ClockMeasure.map κ := by
  apply ae_eq_trim_of_measurable (natFiltration (BrownianClock.measurable hBm κ)).predictable_le_prod
    (hf.comp_measurable (BrownianClock.natural_predictable_clock_measurable hBm hk)).measurable
    (hg.comp_measurable (BrownianClock.natural_predictable_clock_measurable hBm hk)).measurable
  exact ClockMeasure.ae_eq_comp κ hk T
    (ae_of_ae_trim (natFiltration hBm).predictable_le_prod he)

private theorem transport_norm
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    ‖transport hBm κ hk T φ‖ = ‖φ‖ := by
  have he : ‖transport hBm κ hk T φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [lp_two_norm_sq, lp_two_norm_sq]
    calc
      _ = ∫ z, (Real.sqrt κ * φ (ClockMeasure.map κ z)) ^ 2
          ∂trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ) := by
        apply integral_congr_ae
        filter_upwards [transport_coeFn hBm κ hk T φ] with z hz
        rw [hz]
      _ = ∫ z, (Real.sqrt κ * φ (ClockMeasure.map κ z)) ^ 2
          ∂(timeMeasure_T T).prod μ :=
        by simpa only [Pi.pow_def, trimMeasure_T] using
          (integral_trim (μ := (timeMeasure_T T).prod μ)
            (natFiltration (BrownianClock.measurable hBm κ)).predictable_le_prod
            ((predictable hBm κ hk T φ).pow 2)).symm
      _ = (κ : ℝ) * ((κ : ℝ)⁻¹ * ∫ z, (φ z) ^ 2 ∂(timeMeasure_T (κ * T)).prod μ) := by
        simp_rw [mul_pow, Real.sq_sqrt (show 0 ≤ (κ : ℝ) from κ.coe_nonneg)]
        rw [integral_const_mul]
        congr 1
        exact ClockMeasure.integral_comp κ hk T (f := fun z => (φ z) ^ 2)
          (by simpa only [Pi.pow_def, trimMeasure_T] using
            (((Lp.stronglyMeasurable φ).mono (natFiltration hBm).predictable_le_prod).pow 2))
      _ = ∫ z, (φ z) ^ 2 ∂trimMeasure_T (μ := μ) (κ * T) hBm := by
        rw [← mul_assoc, mul_inv_cancel₀ (show (κ : ℝ) ≠ 0 by exact_mod_cast hk.ne'), one_mul]
        exact integral_trim (natFiltration hBm).predictable_le_prod ((Lp.stronglyMeasurable φ).pow 2)
  nlinarith [norm_nonneg (transport hBm κ hk T φ), norm_nonneg φ]

/-- `√κ φ(κt,ω)` in the new driver's genuine predictable L² domain. -/
def clockClass :
    Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm) →ₗᵢ[ℝ]
      Lp ℝ 2 (trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ)) where
  toFun := transport hBm κ hk T
  map_add' φ ψ := by
    apply Lp.ext
    have hi := raw_ae_comp hBm κ hk T (Lp.stronglyMeasurable (φ + ψ))
      ((Lp.stronglyMeasurable φ).add (Lp.stronglyMeasurable ψ)) (Lp.coeFn_add φ ψ)
    filter_upwards [transport_coeFn hBm κ hk T (φ + ψ),
      transport_coeFn hBm κ hk T φ, transport_coeFn hBm κ hk T ψ,
      Lp.coeFn_add (transport hBm κ hk T φ) (transport hBm κ hk T ψ), hi]
      with z hs hφ hψ ha hi
    simp only [Function.comp_def, Pi.add_apply] at hi
    rw [hs, hi, ha, Pi.add_apply, hφ, hψ, mul_add]
  map_smul' c φ := by
    apply Lp.ext
    have hi := raw_ae_comp hBm κ hk T (Lp.stronglyMeasurable (c • φ))
      ((Lp.stronglyMeasurable φ).const_smul c) (Lp.coeFn_smul c φ)
    filter_upwards [transport_coeFn hBm κ hk T (c • φ),
      transport_coeFn hBm κ hk T φ,
      Lp.coeFn_smul c (transport hBm κ hk T φ), hi] with z hs hφ hc hi
    simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul] at hi
    simp only [RingHom.id_apply, hs, hi, hc, Pi.smul_apply, smul_eq_mul, hφ]
    ring
  norm_map' := transport_norm hBm κ hk T

theorem clockClass_coeFn
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    ⇑(clockClass hBm κ hk T φ) =ᵐ[trimMeasure_T (μ := μ) T (BrownianClock.measurable hBm κ)]
      fun z => Real.sqrt κ * φ (ClockMeasure.map κ z) := transport_coeFn hBm κ hk T φ

theorem clockClass_coeFn_product
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    ⇑(clockClass hBm κ hk T φ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => Real.sqrt κ * φ (κ * z.1, z.2) :=
  ae_of_ae_trim (natFiltration (BrownianClock.measurable hBm κ)).predictable_le_prod
    (clockClass_coeFn hBm κ hk T φ)

end ItoPort.ClockLp
