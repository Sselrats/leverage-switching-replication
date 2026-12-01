import ItoPort.CIRClockScaling
import Mathlib.MeasureTheory.Measure.Prod

/-! Actual measure transport for the finite positive linear clock. -/

noncomputable section
namespace ItoPort.ClockMeasure
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

/-- This is an equality of the actual finite time measures, not just a
formal substitution rule for an assumed integrable coefficient. -/
theorem map_timeMeasure (κ : ℝ≥0) (hk : 0 < κ) (T : ℝ≥0) :
    Measure.map (fun t : ℝ≥0 => κ * t) (timeMeasure_T T) =
      (κ : ℝ≥0∞)⁻¹ • timeMeasure_T (κ * T) := by
  have hm : Measurable (fun t : ℝ≥0 => κ * t) := measurable_const.mul measurable_id
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hm hA, Measure.smul_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hk.ne')) (measure_ne_top _ _))).mp
  have hi := CIRClockScaling.integral_mul_clock κ hk T (A.indicator (fun _ => (1 : ℝ)))
  have he : (fun t : ℝ≥0 => A.indicator (fun _ => (1 : ℝ)) (κ * t)) =
      ((fun t : ℝ≥0 => κ * t) ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    funext t
    rfl
  rw [he] at hi
  change (∫ t, (((fun t : ℝ≥0 => κ * t) ⁻¹' A).indicator (1 : ℝ≥0 → ℝ)) t ∂timeMeasure_T T) =
    (κ : ℝ)⁻¹ * (∫ t, (A.indicator (1 : ℝ≥0 → ℝ)) t ∂timeMeasure_T (κ * T)) at hi
  rw [integral_indicator_one (hm hA), integral_indicator_one hA] at hi
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal] using hi

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SFinite μ]

def map (κ : ℝ≥0) (z : ℝ≥0 × Ω) : ℝ≥0 × Ω := (κ * z.1, z.2)

theorem measurable_map (κ : ℝ≥0) : Measurable (map (Ω := Ω) κ) :=
  (measurable_const.mul measurable_fst).prodMk measurable_snd

theorem map_product (κ : ℝ≥0) (hk : 0 < κ) (T : ℝ≥0) :
    Measure.map (map (Ω := Ω) κ) ((timeMeasure_T T).prod μ) =
      (κ : ℝ≥0∞)⁻¹ • (timeMeasure_T (κ * T)).prod μ := by
  have h := Measure.map_prod_map (timeMeasure_T T) μ
    (measurable_const.mul measurable_id : Measurable (fun t : ℝ≥0 => κ * t)) measurable_id
  change (Measure.map (fun t : ℝ≥0 => κ * t) (timeMeasure_T T)).prod (Measure.map id μ) =
    Measure.map (map (Ω := Ω) κ) ((timeMeasure_T T).prod μ) at h
  rw [← h, Measure.map_id, map_timeMeasure κ hk T, Measure.prod_smul_left]

theorem quasiMeasurePreserving (κ : ℝ≥0) (hk : 0 < κ) (T : ℝ≥0) :
    Measure.QuasiMeasurePreserving (map (Ω := Ω) κ) ((timeMeasure_T T).prod μ)
      ((timeMeasure_T (κ * T)).prod μ) := by
  refine ⟨measurable_map κ, ?_⟩
  rw [map_product κ hk T]
  exact Measure.smul_absolutelyContinuous

theorem ae_eq_comp {E : Type*} {f g : ℝ≥0 × Ω → E}
    (κ : ℝ≥0) (hk : 0 < κ) (T : ℝ≥0)
    (he : f =ᵐ[(timeMeasure_T (κ * T)).prod μ] g) :
    (f ∘ map κ) =ᵐ[(timeMeasure_T T).prod μ] g ∘ map κ :=
  (quasiMeasurePreserving κ hk T).ae_eq_comp he

/-- Bochner integration against the actual transported product measure. -/
theorem integral_comp (κ : ℝ≥0) (hk : 0 < κ) (T : ℝ≥0)
    {f : ℝ≥0 × Ω → ℝ} (hf : StronglyMeasurable f) :
    (∫ z, f (map κ z) ∂(timeMeasure_T T).prod μ) =
      (κ : ℝ)⁻¹ * ∫ z, f z ∂(timeMeasure_T (κ * T)).prod μ := by
  rw [← integral_map (measurable_map κ).aemeasurable hf.aestronglyMeasurable,
    map_product κ hk T, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.coe_toReal, smul_eq_mul]

end ItoPort.ClockMeasure
