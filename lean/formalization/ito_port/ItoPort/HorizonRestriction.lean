import ItoPort.HorizonExtension
import MathFin.Foundations.ItoIntegralLocality

/-!
# Restriction of actual finite-horizon Itô integrands

Restriction uses the same representative with the smaller predictable measure.
Zero extension of this restriction is the prefix of the original integrand;
Itô locality then identifies the actual processes before the smaller horizon.
The continuous modifications agree on a single event for all such times.
-/

noncomputable section

namespace ItoPort.HorizonRestriction

open MeasureTheory ProbabilityTheory Filter
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open HorizonExtension
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure μ]

private def restriction (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas) :=
  ((Lp.memLp φ).mono_measure (trim_le a T haT hBmeas)).toLp φ

private theorem restriction_coeFn (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(restriction a T haT hBmeas φ) =ᵐ[trimMeasure_T (μ := μ) a hBmeas] ⇑φ :=
  MemLp.coeFn_toLp _

private theorem restriction_norm_le (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖restriction a T haT hBmeas φ‖ ≤ ‖φ‖ := by
  rw [restriction, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp φ))
    (eLpNorm_mono_measure φ (trim_le a T haT hBmeas))

/-- Actual restriction to a smaller horizon, as a norm contraction. -/
def restrict (a T : ℝ≥0) (haT : a ≤ T) (hBmeas : ∀ t, Measurable (B t)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) →L[ℝ]
      Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas) :=
  LinearMap.mkContinuous
    { toFun := restriction a T haT hBmeas
      map_add' := fun φ ψ => by
        apply Lp.ext
        have hadd := (Lp.coeFn_add φ ψ).filter_mono (ae_mono (trim_le a T haT hBmeas))
        filter_upwards [restriction_coeFn a T haT hBmeas (φ + ψ),
          restriction_coeFn a T haT hBmeas φ, restriction_coeFn a T haT hBmeas ψ,
          Lp.coeFn_add (restriction a T haT hBmeas φ) (restriction a T haT hBmeas ψ),
          hadd] with z hsum hφ hψ hout hin
        simp only [hsum, hout, Pi.add_apply, hφ, hψ, hin]
      map_smul' := fun c φ => by
        apply Lp.ext
        have hsmul := (Lp.coeFn_smul c φ).filter_mono (ae_mono (trim_le a T haT hBmeas))
        filter_upwards [restriction_coeFn a T haT hBmeas (c • φ),
          restriction_coeFn a T haT hBmeas φ,
          Lp.coeFn_smul c (restriction a T haT hBmeas φ), hsmul]
          with z hsum hφ hout hin
        simp only [RingHom.id_apply, hsum, hout, Pi.smul_apply, hφ, hin] }
    1 (fun φ => by
      change ‖restriction a T haT hBmeas φ‖ ≤ 1 * ‖φ‖
      simpa only [one_mul] using restriction_norm_le a T haT hBmeas φ)

theorem restrict_coeFn (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(restrict a T haT hBmeas φ) =ᵐ[trimMeasure_T (μ := μ) a hBmeas] ⇑φ :=
  restriction_coeFn a T haT hBmeas φ

/-- The representative identity also holds for the ordinary product measure. -/
theorem restrict_coeFn_product (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(restrict a T haT hBmeas φ) =ᵐ[(timeMeasure_T a).prod μ] ⇑φ :=
  ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (restrict_coeFn a T haT hBmeas φ)

theorem restrict_norm_le (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖restrict a T haT hBmeas φ‖ ≤ ‖φ‖ :=
  restriction_norm_le a T haT hBmeas φ

/-- Zero extending the restriction selects exactly the original prefix. -/
theorem zeroExtend_restrict (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    zeroExtend a T haT hBmeas (restrict a T haT hBmeas φ) =
      φ - restrictAfterCLM T a hBmeas φ := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hBmeas).predictable
  apply Lp.ext
  have hr : ⇑(restrict a T haT hBmeas φ) =ᵐ[
      (trimMeasure_T (μ := μ) T hBmeas).restrict (band a)] ⇑φ := by
    rw [trim_restrict_band a T haT hBmeas]
    exact restrict_coeFn a T haT hBmeas φ
  have hi := (ae_eq_restrict_iff_indicator_ae_eq (band_measurable a hBmeas)).mp hr
  filter_upwards [zeroExtend_coeFn a T haT hBmeas (restrict a T haT hBmeas φ), hi,
    Lp.coeFn_sub φ (restrictAfterCLM T a hBmeas φ),
    coeFn_restrictAfterCLM T a hBmeas φ,
    ae_fst_mem_Ioc_trimMeasure_T (μ := μ) T hBmeas] with z he hi hs ht hz
  rw [he, hi, hs, Pi.sub_apply, ht]
  by_cases hza : z.1 ≤ a
  · rw [ite_eq_right (not_lt.mpr hza), sub_zero]
    exact Set.indicator_of_mem (show z ∈ band a from ⟨⟨hz.1, hza⟩, Set.mem_univ _⟩) _
  · rw [ite_eq_left (lt_of_not_ge hza), sub_self]
    exact Set.indicator_of_notMem (fun h => hza h.1.2) _

variable (hB : IsPreBrownianReal B μ)

/-- Restricting the actual integrand preserves its Itô process through the new horizon. -/
theorem itoProcess_restrict (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (t : ℝ≥0) (ht : t ≤ a)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    itoProcessCLM hB a t hBmeas (restrict a T haT hBmeas φ) =
      itoProcessCLM hB T t hBmeas φ := by
  rw [← itoProcess_zeroExtend hB a T haT hBmeas t, zeroExtend_restrict, map_sub]
  have hz : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas,
      z.1 ≤ t → (restrictAfterCLM T a hBmeas φ) z = 0 := by
    filter_upwards [coeFn_restrictAfterCLM T a hBmeas φ] with z hz hzt
    rw [hz, ite_eq_right (not_lt.mpr (hzt.trans ht))]
  rw [itoProcessCLM_eq_zero_of_vanishes_before hB T t (ht.trans haT) hBmeas _ hz,
    sub_zero]

/-- The smaller terminal integral is the original process at the smaller horizon. -/
theorem itoIntegral_restrict (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    itoIntegralCLM_T hB a hBmeas (restrict a T haT hBmeas φ) =
      itoProcessCLM hB T a hBmeas φ := by
  rw [← itoProcessCLM_terminal_eq hB a hBmeas,
    itoProcess_restrict hB a T haT hBmeas a le_rfl φ]

include hB in
/-- Continuous representatives agree on one common event before the new horizon. -/
theorem itoContinuousMod_restrict (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      itoContinuousMod a hBmeas (restrict a T haT hBmeas φ) t ω =
        itoContinuousMod T hBmeas φ t ω := by
  have hl : ∀ᵐ ω ∂μ, Continuous fun t : Set.Icc (0 : ℝ≥0) a =>
      itoContinuousMod a hBmeas (restrict a T haT hBmeas φ) t ω := by
    filter_upwards [itoContinuousMod_continuousOn hB a hBmeas hBcont
      (restrict a T haT hBmeas φ)] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
  have hr : ∀ᵐ ω ∂μ, Continuous fun t : Set.Icc (0 : ℝ≥0) a =>
      itoContinuousMod T hBmeas φ t ω := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont φ] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => ⟨t.property.1, t.property.2.trans haT⟩)
  have he : ∀ t : Set.Icc (0 : ℝ≥0) a,
      (fun ω => itoContinuousMod a hBmeas (restrict a T haT hBmeas φ) t ω) =ᵐ[μ]
        (fun ω => itoContinuousMod T hBmeas φ t ω) := by
    intro t
    filter_upwards [itoContinuousMod_modification hB a hBmeas hBcont
      (restrict a T haT hBmeas φ) t.property.2,
      itoContinuousMod_modification hB T hBmeas hBcont φ (t.property.2.trans haT)]
      with ω hl hr
    rw [hl, hr, itoProcess_restrict hB a T haT hBmeas t t.property.2 φ]
  filter_upwards [indistinguishable_of_modification hl hr he] with ω hω t ht
  exact hω ⟨t, zero_le, ht⟩

end ItoPort.HorizonRestriction
