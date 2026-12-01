import ItoPort.CIRTimeBridge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Genuine finite-horizon integrals and product L1 under a positive linear clock. -/

noncomputable section
namespace ItoPort.CIRClockScaling
open MeasureTheory Set
open MathFin.ItoIntegralCLM
open scoped NNReal

theorem intervalIntegrable_extend_iff (T : ℝ≥0) (f : ℝ≥0 → ℝ) :
    IntervalIntegrable (fun t : ℝ => f t.toNNReal) volume 0 T ↔
      Integrable f (timeMeasure_T T) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
  change Integrable (fun t : ℝ => f t.toNNReal)
    (Switching.FiniteHorizonOccupation.timeMeasure T) ↔ _
  simpa only [Real.toNNReal_coe] using
    CIRTimeBridge.integrable_time_iff T (fun t : ℝ => f t.toNNReal)

theorem integral_mul_clock (kappa : ℝ≥0) (hk : 0 < kappa) (T : ℝ≥0) (f : ℝ≥0 → ℝ) :
    (∫ t, f (kappa * t) ∂timeMeasure_T T) =
      (kappa : ℝ)⁻¹ * ∫ t, f t ∂timeMeasure_T (kappa * T) := by
  have hkR : (kappa : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => f t.toNNReal)
    (a := (0 : ℝ)) (b := (T : ℝ)) hkR
  simp only [Real.toNNReal_mul kappa.coe_nonneg, Real.toNNReal_coe, mul_zero,
    smul_eq_mul, ← NNReal.coe_mul] at h
  rw [CIRTimeBridge.intervalIntegral_eq T (fun t : ℝ => f (kappa * t.toNNReal)),
    CIRTimeBridge.intervalIntegral_eq (kappa * T) (fun t : ℝ => f t.toNNReal)] at h
  simpa only [Real.toNNReal_coe] using h

theorem integrable_mul_clock_iff (kappa : ℝ≥0) (hk : 0 < kappa) (T : ℝ≥0) (f : ℝ≥0 → ℝ) :
    Integrable (fun t => f (kappa * t)) (timeMeasure_T T) ↔
      Integrable f (timeMeasure_T (kappa * T)) := by
  rw [← intervalIntegrable_extend_iff T, ← intervalIntegrable_extend_iff (kappa * T)]
  have hkR : (kappa : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h := IntervalIntegrable.comp_mul_left_iff (f := fun t : ℝ => f t.toNNReal)
    (a := (0 : ℝ)) (b := ((kappa * T : ℝ≥0) : ℝ)) hkR
  simpa only [Real.toNNReal_mul kappa.coe_nonneg, Real.toNNReal_coe, zero_div,
    NNReal.coe_mul, mul_div_cancel_left₀ _ hkR] using h

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SFinite μ]

theorem integrable_prod_mul_clock (kappa : ℝ≥0) (hk : 0 < kappa) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → ℝ} (hm : Measurable (Function.uncurry X))
    (hX : Integrable (Function.uncurry X) ((timeMeasure_T (kappa * T)).prod μ)) :
    Integrable (fun z : ℝ≥0 × Ω => X (kappa * z.1) z.2) ((timeMeasure_T T).prod μ) := by
  have hmc : Measurable (fun z : ℝ≥0 × Ω => X (kappa * z.1) z.2) :=
    hm.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
  apply (integrable_prod_iff' hmc.aestronglyMeasurable).mpr
  refine ⟨hX.prod_left_ae.mono (fun ω hω => (integrable_mul_clock_iff kappa hk T _).mpr hω), ?_⟩
  have hh := hX.norm.integral_prod_right.const_mul (kappa : ℝ)⁻¹
  apply hh.congr
  exact ae_of_all μ (fun ω => (integral_mul_clock kappa hk T (fun t => ‖X t ω‖)).symm)

/-- Positive rescaling of the actual state retains its finite-horizon product moment. -/
theorem integrable_prod_scaled_state (theta : ℝ) (kappa : ℝ≥0) (hk : 0 < kappa) (T : ℝ≥0)
    {X : ℝ≥0 → Ω → ℝ} (hm : Measurable (Function.uncurry X))
    (hX : Integrable (Function.uncurry X) ((timeMeasure_T (kappa * T)).prod μ)) :
    Integrable (fun z : ℝ≥0 × Ω => theta * X (kappa * z.1) z.2) ((timeMeasure_T T).prod μ) :=
  (integrable_prod_mul_clock kappa hk T hm hX).const_mul theta

end ItoPort.CIRClockScaling
