import ItoPort.CIRTimeBridge
import ItoPort.CIRPredictable
import ItoPort.StoppingApproximation
import ItoPort.CIRLocalModification

/-!
# Drift integrals at capped random times

For an integrable path, integration up to `min(τ,T)` equals integration over the
fixed horizon with the endpoint-inclusive stopping mask. Both integrability
statements are proved before the identity is exposed. This is a pathwise
Lebesgue-integral result and requires no stopping-time hypothesis on `τ`.

The common-event integral equation of the concrete finite-horizon Picard solution
is then evaluated at the cap. Its original stochastic integral class is unchanged;
no stochastic stopping identity is asserted here.
-/

noncomputable section

namespace ItoPort.StoppedDrift

open MeasureTheory Filter Set ProbabilityTheory
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal

variable {Ω : Type*}

/-- Restricting the integration horizon preserves integrability. -/
theorem integrable_to_bound {T c : ℝ≥0} (hc : c ≤ T) {f : ℝ≥0 → ℝ}
    (hf : Integrable f (timeMeasure_T T)) : Integrable f (timeMeasure_T c) :=
  hf.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hc) le_rfl)

/-- The deterministic mask is an actual measurable indicator. -/
theorem boundMask_eq_indicator (c : ℝ≥0) (f : ℝ≥0 → ℝ) :
    (fun s => (if s ≤ c then (1 : ℝ) else 0) * f s) = (Iic c).indicator f := by
  classical
  funext s
  by_cases hs : s ≤ c <;> simp [hs]

/-- Both sides are integrable; the equality follows from restricting to the
intersection `(0,T] ∩ [0,c] = (0,c]`. -/
theorem bound_integrability_and_integral {T c : ℝ≥0} (hc : c ≤ T)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure_T T)) :
    Integrable f (timeMeasure_T c) ∧
    Integrable (fun s => (if s ≤ c then (1 : ℝ) else 0) * f s) (timeMeasure_T T) ∧
    (∫ s, f s ∂timeMeasure_T c) =
      ∫ s, (if s ≤ c then (1 : ℝ) else 0) * f s ∂timeMeasure_T T := by
  refine ⟨integrable_to_bound hc hf, ?_, ?_⟩
  · rw [boundMask_eq_indicator]
    exact hf.indicator measurableSet_Iic
  · rw [boundMask_eq_indicator]
    change (∫ s in Ioc (0 : ℝ≥0) c, f s ∂timeMeasure) =
      ∫ s in Ioc (0 : ℝ≥0) T, (Iic c).indicator f s ∂timeMeasure
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr hc]

/-- Finite-horizon restriction of the actual stopping mask agrees with the cap mask. -/
theorem stoppingMask_eq_capMask (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) {s : ℝ≥0} (hs : s ≤ T) :
    CIRPredictable.stoppingMask τ s ω =
      if s ≤ StoppingApproximation.cap T τ ω then (1 : ℝ) else 0 := by
  have hiff : s ≤ StoppingApproximation.cap T τ ω ↔ (s : WithTop ℝ≥0) ≤ τ ω := by
    rw [← WithTop.coe_le_coe, StoppingApproximation.coe_cap, le_min_iff,
      WithTop.coe_le_coe, and_iff_left hs]
  simp only [CIRPredictable.stoppingMask, hiff]

theorem mask_mul_ae_capMask (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (f : ℝ≥0 → ℝ) (ω : Ω) :
    (fun s => CIRPredictable.stoppingMask τ s ω * f s)
      =ᵐ[timeMeasure_T T]
      fun s => (if s ≤ StoppingApproximation.cap T τ ω then (1 : ℝ) else 0) * f s := by
  filter_upwards [show ∀ᵐ s ∂timeMeasure_T T, s ∈ Ioc (0 : ℝ≥0) T from
    ae_restrict_mem measurableSet_Ioc] with s hs
  rw [stoppingMask_eq_capMask T τ ω hs.2]

/-- Integrability of the stopped and masked paths is preserved along with the identity. -/
theorem cap_integrability_and_integral (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure_T T)) (ω : Ω) :
    Integrable f (timeMeasure_T (StoppingApproximation.cap T τ ω)) ∧
    Integrable (fun s => CIRPredictable.stoppingMask τ s ω * f s) (timeMeasure_T T) ∧
    (∫ s, f s ∂timeMeasure_T (StoppingApproximation.cap T τ ω)) =
      ∫ s, CIRPredictable.stoppingMask τ s ω * f s ∂timeMeasure_T T := by
  obtain ⟨hc, hm, heq⟩ :=
    bound_integrability_and_integral (StoppingApproximation.cap_le T τ ω) hf
  have hmask := mask_mul_ae_capMask T τ f ω
  exact ⟨hc, hm.congr hmask.symm, heq.trans (integral_congr_ae hmask.symm)⟩

theorem integrable_cap (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure_T T)) (ω : Ω) :
    Integrable f (timeMeasure_T (StoppingApproximation.cap T τ ω)) :=
  (cap_integrability_and_integral T τ hf ω).1

theorem integrable_mask (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure_T T)) (ω : Ω) :
    Integrable (fun s => CIRPredictable.stoppingMask τ s ω * f s) (timeMeasure_T T) :=
  (cap_integrability_and_integral T τ hf ω).2.1

theorem integral_cap_eq_mask (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure_T T)) (ω : Ω) :
    (∫ s, f s ∂timeMeasure_T (StoppingApproximation.cap T τ ω)) =
      ∫ s, CIRPredictable.stoppingMask τ s ω * f s ∂timeMeasure_T T :=
  (cap_integrability_and_integral T τ hf ω).2.2

/-- Real interval-integral notation agrees with the actual nonnegative-time masked integral. -/
theorem intervalIntegral_cap_eq_mask (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 (T : ℝ)) (ω : Ω) :
    (∫ s in (0 : ℝ)..(StoppingApproximation.cap T τ ω : ℝ), f s) =
      ∫ s : ℝ≥0, CIRPredictable.stoppingMask τ s ω * f s ∂timeMeasure_T T := by
  have hreal : Integrable f (Switching.FiniteHorizonOccupation.timeMeasure (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hf
  have hnn := (CIRTimeBridge.integrable_time_iff T f).mp hreal
  rw [CIRTimeBridge.intervalIntegral_eq]
  exact integral_cap_eq_mask T τ hnn ω

/-- A nonnegative-time path may equivalently be extended by its value at zero at negative times. -/
theorem intervalIntegral_toNNReal_cap_eq_mask (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    {f : ℝ≥0 → ℝ} (hf : Integrable f (timeMeasure_T T)) (ω : Ω) :
    (∫ s in (0 : ℝ)..(StoppingApproximation.cap T τ ω : ℝ), f s.toNNReal) =
      ∫ s, CIRPredictable.stoppingMask τ s ω * f s ∂timeMeasure_T T := by
  rw [CIRTimeBridge.intervalIntegral_eq]
  simpa only [Real.toNNReal_coe] using integral_cap_eq_mask T τ hf ω

section AlmostEverywhere

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem ae_cap_integrability_and_integral (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (f : ℝ≥0 → Ω → ℝ) (hf : ∀ᵐ ω ∂μ, Integrable (fun s => f s ω) (timeMeasure_T T)) :
    ∀ᵐ ω ∂μ,
      Integrable (fun s => f s ω) (timeMeasure_T (StoppingApproximation.cap T τ ω)) ∧
      Integrable (fun s => CIRPredictable.stoppingMask τ s ω * f s ω) (timeMeasure_T T) ∧
      (∫ s, f s ω ∂timeMeasure_T (StoppingApproximation.cap T τ ω)) =
        ∫ s, CIRPredictable.stoppingMask τ s ω * f s ω ∂timeMeasure_T T :=
  hf.mono fun ω hω => cap_integrability_and_integral T τ hω ω

/-- Evaluate a common-event equation at the cap and rewrite only its deterministic drift.
The noise process `M` remains the same process evaluated at the same random time. -/
theorem ae_equation_at_cap (T : ℝ≥0) (x₀ : ℝ) (τ : Ω → WithTop ℝ≥0)
    (X M : ℝ≥0 → Ω → ℝ) (b : ℝ → ℝ)
    (hint : ∀ᵐ ω ∂μ, Integrable (fun s => b (X s ω)) (timeMeasure_T T))
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t, b (X s ω) ∂timeMeasure) + M t ω) :
    ∀ᵐ ω ∂μ, X (StoppingApproximation.cap T τ ω) ω = x₀ +
      (∫ s, CIRPredictable.stoppingMask τ s ω * b (X s ω) ∂timeMeasure_T T) +
      M (StoppingApproximation.cap T τ ω) ω := by
  filter_upwards [hint, heq] with ω hi he
  calc X (StoppingApproximation.cap T τ ω) ω = x₀ +
        (∫ s, b (X s ω) ∂timeMeasure_T (StoppingApproximation.cap T τ ω)) +
        M (StoppingApproximation.cap T τ ω) ω :=
      he _ (StoppingApproximation.cap_le T τ ω)
    _ = _ := by rw [integral_cap_eq_mask T τ hi ω]

end AlmostEverywhere

section ActualSolution

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
  (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
  (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ)
  (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1)

/-- Every drift path of the actual repaired Picard solution is integrable on its finite horizon. -/
theorem process_drift_integrable (ω : Ω) :
    Integrable (fun s => b (CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc s ω))
      (timeMeasure_T T) := by
  have hcont := hb.continuous.comp
    (CIRLocalModification.process_continuous hB T hBmeas hBcont hb hσ x₀ hc ω)
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Concrete finite-horizon Picard solution at an arbitrary capped random time.
The stochastic term still uses exactly the original raw predictable L² class. -/
theorem process_equation_at_cap (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂μ,
      CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc
        (StoppingApproximation.cap T τ ω) ω = x₀ +
      (∫ s, CIRPredictable.stoppingMask τ s ω *
        b (CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc s ω)
          ∂timeMeasure_T T) +
      itoContinuousMod T hBmeas
        (CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc)
        (StoppingApproximation.cap T τ ω) ω := by
  apply ae_equation_at_cap T x₀ τ
    (CIRLocalModification.process hB T hBmeas hBcont hb hσ x₀ hc)
    (fun t ω => itoContinuousMod T hBmeas
      (CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) t ω) b
  · exact ae_of_all _ (process_drift_integrable hB T hBmeas hBcont hb hσ x₀ hc)
  · filter_upwards [CIRLocalModification.process_integral_equation hB T hBmeas hBcont hb hσ x₀ hc]
      with ω hω t ht
    simpa only [min_eq_left ht] using hω t

end ActualSolution

end ItoPort.StoppedDrift
