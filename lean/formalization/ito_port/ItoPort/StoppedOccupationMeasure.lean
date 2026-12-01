import MathFin.Foundations.ItoIntegralCLM
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The actual occupation measure up to a random finite horizon

This is the pushforward of the time-probability product restricted to the
random interval `(0,r ω]`. Its mass is the expected horizon. Integrability
against this measure gives genuine pathwise integrability and Fubini's signed
expectation identity; no occupation identity is assumed.
-/

noncomputable section
namespace ItoPort.StoppedOccupationMeasure
open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def window (r : Ω → ℝ≥0) : Set (Ω × ℝ≥0) := {z | z.2 ∈ Ioc 0 (r z.1)}

def measure (X : ℝ≥0 → Ω → ℝ) (r : Ω → ℝ≥0) (μ : Measure Ω) : Measure ℝ :=
  Measure.map (fun z : Ω × ℝ≥0 => X z.2 z.1)
    ((μ.prod timeMeasure).restrict (window r))

theorem measurableSet_window {r : Ω → ℝ≥0} (hr : Measurable r) :
    MeasurableSet (window r) := by
  change MeasurableSet ({z : Ω × ℝ≥0 | (0 : ℝ≥0) < z.2} ∩
    {z : Ω × ℝ≥0 | z.2 ≤ r z.1})
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hr.comp measurable_fst))

theorem mass {X : ℝ≥0 → Ω → ℝ} {r : Ω → ℝ≥0}
    (hX : Measurable (fun z : Ω × ℝ≥0 => X z.2 z.1)) (hr : Measurable r) :
    measure X r μ univ = ∫⁻ ω, (r ω : ℝ≥0∞) ∂μ := by
  rw [measure, Measure.map_apply hX MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [Measure.prod_apply (measurableSet_window hr)]
  apply lintegral_congr
  intro ω
  change timeMeasure (Ioc 0 (r ω)) = _
  simp [timeMeasure_Ioc]

theorem finite {X : ℝ≥0 → Ω → ℝ} {r : Ω → ℝ≥0}
    (hX : Measurable (fun z : Ω × ℝ≥0 => X z.2 z.1)) (hr : Measurable r)
    (hmean : (∫⁻ ω, (r ω : ℝ≥0∞) ∂μ) ≠ ⊤) : IsFiniteMeasure (measure X r μ) :=
  ⟨by rw [mass hX hr]; exact hmean.lt_top⟩

theorem positive {X : ℝ≥0 → Ω → ℝ} {r : Ω → ℝ≥0}
    (hX : Measurable (fun z : Ω × ℝ≥0 => X z.2 z.1))
    (hpos : ∀ t ω, 0 < X t ω) : ∀ᵐ y ∂measure X r μ, 0 < y := by
  rw [measure, ae_map_iff hX.aemeasurable measurableSet_Ioi]
  exact ae_of_all _ fun z => hpos z.2 z.1

theorem integral_eq [SFinite μ] {X : ℝ≥0 → Ω → ℝ} {r : Ω → ℝ≥0}
    (hX : Measurable (fun z : Ω × ℝ≥0 => X z.2 z.1)) (hr : Measurable r)
    {f : ℝ → ℝ} (hf : Integrable f (measure X r μ)) :
    (∀ᵐ ω ∂μ, Integrable (fun t => f (X t ω)) (timeMeasure_T (r ω))) ∧
      Integrable (fun ω => ∫ t, f (X t ω) ∂timeMeasure_T (r ω)) μ ∧
      (∫ y, f y ∂measure X r μ) =
        ∫ ω, ∫ t, f (X t ω) ∂timeMeasure_T (r ω) ∂μ := by
  have hm := measurableSet_window hr
  have hi : Integrable (fun z : Ω × ℝ≥0 => f (X z.2 z.1))
      ((μ.prod timeMeasure).restrict (window r)) :=
    (integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable).mp hf
  have hj := (integrable_indicator_iff hm).mpr hi
  have he (ω : Ω) : (fun t => (window r).indicator
      (fun z : Ω × ℝ≥0 => f (X z.2 z.1)) (ω, t)) =
      (Ioc 0 (r ω)).indicator (fun t => f (X t ω)) := rfl
  have hint (ω : Ω) :
      (∫ t, (window r).indicator (fun z : Ω × ℝ≥0 => f (X z.2 z.1)) (ω,t)
        ∂timeMeasure) = ∫ t, f (X t ω) ∂timeMeasure_T (r ω) := by
    rw [he ω, integral_indicator measurableSet_Ioc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hj.prod_right_ae] with ω hω
    rw [he ω] at hω
    exact (integrable_indicator_iff measurableSet_Ioc).mp hω
  · simpa only [hint] using hj.integral_prod_left
  · rw [measure, integral_map hX.aemeasurable hf.aestronglyMeasurable,
      ← integral_indicator hm, integral_prod _ hj]
    simp_rw [hint]

end ItoPort.StoppedOccupationMeasure
