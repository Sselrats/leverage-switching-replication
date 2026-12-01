import ItoPort.CIRStoppingOccupation

/-!+# Genuine stopped CIR coefficient energy on the whole time axis

An integrable stopping time gives an integrable masked state under the actual
infinite-time product measure. Consequently every bounded predictable slope
times the stopped CIR diffusion belongs to L² on that measure. This is an
integrand theorem; terminal stochastic-integral centering is a separate bridge.
-/

noncomputable section
namespace ItoPort.CIRStoppingEnergy
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    {hBm : ∀ t, Measurable (B t)} {F x : ℝ}
    (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)
    (τ : Ω → WithTop ℝ≥0)

def maskedState (z : ℝ≥0 × Ω) : ℝ :=
  CIRPredictable.stoppingMask τ z.1 z.2 * S.process z.1 z.2

theorem maskedState_nonneg (z : ℝ≥0 × Ω) : 0 ≤ maskedState S τ z := by
  have hp := (S.positive z.1 z.2).le
  dsimp [maskedState, CIRPredictable.stoppingMask]
  split_ifs <;> positivity

theorem maskedState_measurable (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (maskedState S τ) :=
  (((CIRPredictable.stoppingMask_stronglyPredictable hτ).mono
    𝓕.predictable_le_prod).mul S.measurable.stronglyMeasurable).measurable

theorem path_integrable_and_integral {ω : Ω} (hf : τ ω ≠ ⊤) :
    Integrable (fun t => maskedState S τ (t, ω)) timeMeasure ∧
      (∫ t, maskedState S τ (t, ω) ∂timeMeasure) =
        CIRStoppingOccupation.occupation S τ ω := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hf
  have hz : ∀ᵐ t ∂timeMeasure, t ≠ (0 : ℝ≥0) := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_eq_eq_singleton] using timeMeasure_singleton 0
  have he : (fun t => maskedState S τ (t, ω)) =ᵐ[timeMeasure]
      (Ioc 0 r).indicator (fun t => S.process t ω) := by
    filter_upwards [hz] with t ht
    have ht0 : 0 < t := pos_iff_ne_zero.mpr ht
    by_cases htr : t ≤ r
    · simp only [maskedState, CIRPredictable.stoppingMask, ← hr, WithTop.coe_le_coe,
        ite_eq_left htr, one_mul, indicator_of_mem (show t ∈ Ioc 0 r from ⟨ht0, htr⟩)]
    · simp only [maskedState, CIRPredictable.stoppingMask, ← hr, WithTop.coe_le_coe,
        ite_eq_right htr, zero_mul,
        indicator_of_notMem (show t ∉ Ioc 0 r from fun h => htr h.2)]
  have hi : Integrable ((Ioc 0 r).indicator (fun t => S.process t ω)) timeMeasure :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (CIRStoppingOccupation.path_integrable S r ω)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioc]
  simp only [CIRStoppingOccupation.occupation, ← hr, WithTop.untopD_coe, timeMeasure_T]

variable (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (hτ : IsStoppingTime 𝓕 τ) (hmean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤)
include hB hBc hnull hτ hmean

/-- Tonelli and the proved stopped SDE estimate give true product L¹, not a
bound on a possibly undefined Bochner integral. -/
theorem maskedState_integrable : Integrable (maskedState S τ) (timeMeasure.prod μ) := by
  obtain ⟨hf, _, hi, _, _, _⟩ :=
    CIRStoppingOccupation.integrable_stopping_time_bounds S τ hB hBc hnull hτ hmean
  have hm := maskedState_measurable S τ hτ
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (maskedState_nonneg S τ)),
    lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  have he : (fun ω => ∫⁻ t, ENNReal.ofReal (maskedState S τ (t, ω)) ∂timeMeasure) =ᵐ[μ]
      fun ω => ENNReal.ofReal (CIRStoppingOccupation.occupation S τ ω) := by
    filter_upwards [hf] with ω hω
    obtain ⟨hpi, hpe⟩ := path_integrable_and_integral S τ hω
    rw [← ofReal_integral_eq_lintegral_ofReal hpi
      (ae_of_all _ fun t => maskedState_nonneg S τ (t, ω)), hpe]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (CIRStoppingOccupation.occupation_nonneg S τ))]
  exact ENNReal.ofReal_lt_top

theorem integral_maskedState_le :
    (∫ z, maskedState S τ z ∂timeMeasure.prod μ) ≤
      x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ := by
  obtain ⟨hf, _, _, hb, _, _⟩ :=
    CIRStoppingOccupation.integrable_stopping_time_bounds S τ hB hBc hnull hτ hmean
  rw [integral_prod_symm _ (maskedState_integrable S τ hB hBc hnull hτ hmean)]
  calc
    _ = ∫ ω, CIRStoppingOccupation.occupation S τ ω ∂μ :=
      integral_congr_ae (hf.mono fun ω hω => (path_integrable_and_integral S τ hω).2)
    _ ≤ _ := hb

/-- The actual stopped bounded-slope diffusion has finite energy on the
whole time axis, with the manuscript's explicit occupation constant. -/
theorem stopped_coefficient_memLp_and_energy {H : ℝ≥0 → Ω → ℝ} {K : ℝ}
    (hF : 0 < F) (hK : 0 ≤ K) (hH : IsStronglyPredictable 𝓕 H)
    (hHbound : ∀ t ω, |H t ω| ≤ K) :
    MemLp (fun z : ℝ≥0 × Ω => CIRPredictable.stoppingMask τ z.1 z.2 *
      H z.1 z.2 * Real.sqrt (2 * S.process z.1 z.2 / F)) 2 (timeMeasure.prod μ) ∧
    (∫ z : ℝ≥0 × Ω, (CIRPredictable.stoppingMask τ z.1 z.2 *
      H z.1 z.2 * Real.sqrt (2 * S.process z.1 z.2 / F)) ^ 2 ∂timeMeasure.prod μ) ≤
        (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) := by
  have hsrc := maskedState_integrable S τ hB hBc hnull hτ hmean
  have hh : AEStronglyMeasurable (Function.uncurry H) (timeMeasure.prod μ) :=
    (hH.mono 𝓕.predictable_le_prod).aestronglyMeasurable
  have he : (fun z : ℝ≥0 × Ω => CIRPredictable.stoppingMask τ z.1 z.2 *
      H z.1 z.2 * Real.sqrt (2 * S.process z.1 z.2 / F)) =
      CIRIntegrandL2.integrand F (Function.uncurry H) (maskedState S τ) := by
    funext z
    change CIRPredictable.stoppingMask τ z.1 z.2 * H z.1 z.2 *
      Real.sqrt (2 * S.process z.1 z.2 / F) = H z.1 z.2 *
        Real.sqrt (2 * (CIRPredictable.stoppingMask τ z.1 z.2 * S.process z.1 z.2) / F)
    have hm : CIRPredictable.stoppingMask τ z.1 z.2 = 0 ∨
        CIRPredictable.stoppingMask τ z.1 z.2 = 1 := by
      unfold CIRPredictable.stoppingMask
      split_ifs <;> simp
    rcases hm with hm | hm
    · rw [hm]
      simp only [zero_mul, mul_zero, zero_div, Real.sqrt_zero]
    · rw [hm]
      simp only [one_mul]
  rw [he]
  refine ⟨CIRIntegrandL2.memLp_integrand hF hK hsrc hh
    (ae_of_all _ (maskedState_nonneg S τ)) (ae_of_all _ fun z => hHbound z.1 z.2), ?_⟩
  calc
    _ = ∫ z, CIRIntegrandL2.integrand F (Function.uncurry H) (maskedState S τ) z ^ 2
        ∂timeMeasure.prod μ := integral_congr_ae (ae_of_all _ fun z =>
          congrArg (fun y : ℝ => y ^ 2) (congrFun he z))
    _ ≤ _ := (CIRIntegrandL2.integral_integrand_sq_le hF hK hsrc hh
      (ae_of_all _ (maskedState_nonneg S τ)) (ae_of_all _ fun z => hHbound z.1 z.2)).trans
        (mul_le_mul_of_nonneg_left (integral_maskedState_le S τ hB hBc hnull hτ hmean)
          (by positivity))

end ItoPort.CIRStoppingEnergy
