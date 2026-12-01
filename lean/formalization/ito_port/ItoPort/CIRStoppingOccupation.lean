import ItoPort.CIRConstructedProcess
import ItoPort.FilteredItoMartingale
import ItoPort.ConditionalSwitchingNoise
import ItoPort.StoppingTimeFiniteMean

/-!+# Actual CIR occupation at integrable stopping times

The filtration may be any supplied Brownian filtration containing ambient
measurable null sets at time zero. Bounded optional sampling is applied to an
actual continuous modification of the existing Ito integral. The stopped
state and occupation are proved integrable before taking their expectations.
Fatou then proves the unbounded-time estimates from a genuine finite extended
mean of the stopping time. No uniform-integrability claim is based only on
bounded first moments, and no random-initial or conditional restart is asserted.
-/

noncomputable section
namespace ItoPort.CIRStoppingOccupation

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A stopping time in the supplied filtration may be used in the actual
finite-horizon Ito process, even when it is not a natural-filtration time. -/
theorem capped_noise_integrable_centered
    (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (T : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBm)) :
    Integrable (fun ω => itoContinuousMod T hBm φ (StoppingApproximation.cap T τ ω) ω) μ ∧
      (∫ ω, itoContinuousMod T hBm φ (StoppingApproximation.cap T τ ω) ω ∂μ) = 0 := by
  obtain ⟨M, hMc, hM, hmod, _, hagree⟩ :=
    FilteredItoMartingale.exists_continuous_martingale_modification hB T hBm hBc hnull φ
  have hc := StoppingApproximation.cap_isStoppingTime 𝓕 T hτ
  have hproj := hM.stoppedValue_ae_eq_condExp_of_le_const'
    (fun ω _ => (hMc ω).continuousAt.continuousWithinAt) hc
    (fun ω => WithTop.coe_le_coe.mpr (StoppingApproximation.cap_le T τ ω))
  have he : (fun ω => itoContinuousMod T hBm φ (StoppingApproximation.cap T τ ω) ω)
      =ᵐ[μ] stoppedValue M (fun ω => (StoppingApproximation.cap T τ ω : WithTop ℝ≥0)) := by
    filter_upwards [hagree] with ω hω
    simpa only [stoppedValue, WithTop.untopA, WithTop.untopD_coe] using
      (hω _ (StoppingApproximation.cap_le T τ ω)).symm
  refine ⟨integrable_condExp.congr (he.trans hproj).symm, ?_⟩
  rw [integral_congr_ae (he.trans hproj), integral_condExp hc.measurableSpace_le,
    integral_congr_ae (hmod T), itoProcessCLM_terminal_eq]
  exact integral_itoIntegralCLM_T hB.toIsPreBrownianReal T hBm φ

variable {hBm : ∀ t, Measurable (B t)} {F x : ℝ}
    (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)
    (τ : Ω → WithTop ℝ≥0)

def cappedOccupation (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s, S.process s ω ∂timeMeasure_T (StoppingApproximation.cap T τ ω)

def occupation (ω : Ω) : ℝ := ∫ s, S.process s ω ∂timeMeasure_T ((τ ω).untopD 0)

def terminalState (ω : Ω) : ℝ := S.process ((τ ω).untopD 0) ω

theorem path_integrable (T : ℝ≥0) (ω : Ω) :
    Integrable (fun s => S.process s ω) (timeMeasure_T T) :=
  (S.continuous ω).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem cappedOccupation_nonneg (T : ℝ≥0) (ω : Ω) : 0 ≤ cappedOccupation S τ T ω :=
  integral_nonneg fun _ => (S.positive _ ω).le

theorem occupation_nonneg (ω : Ω) : 0 ≤ occupation S τ ω :=
  integral_nonneg fun _ => (S.positive _ ω).le

theorem masked_state_integrable (hτ : IsStoppingTime 𝓕 τ) (T : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω => CIRPredictable.stoppingMask τ z.1 z.2 *
      S.process z.1 z.2) ((timeMeasure_T T).prod μ) := by
  have hm := (CIRPredictable.stoppingMask_stronglyPredictable hτ).mono 𝓕.predictable_le_prod
  apply (S.integrable_prod T).mono' (hm.mul S.measurable.stronglyMeasurable).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    change |CIRPredictable.stoppingMask τ z.1 z.2 * S.process z.1 z.2| ≤ S.process z.1 z.2
    have hm0 : 0 ≤ CIRPredictable.stoppingMask τ z.1 z.2 := by
      unfold CIRPredictable.stoppingMask
      split_ifs <;> norm_num
    have hm1 : CIRPredictable.stoppingMask τ z.1 z.2 ≤ 1 := by
      unfold CIRPredictable.stoppingMask
      split_ifs <;> norm_num
    rw [abs_mul, abs_of_nonneg hm0, abs_of_pos (S.positive z.1 z.2)]
    exact mul_le_of_le_one_left (S.positive z.1 z.2).le hm1

theorem cappedOccupation_eq_mask (T : ℝ≥0) (ω : Ω) :
    cappedOccupation S τ T ω = ∫ s, CIRPredictable.stoppingMask τ s ω *
      S.process s ω ∂timeMeasure_T T :=
  StoppedDrift.integral_cap_eq_mask T τ (path_integrable S T ω) ω

theorem cappedOccupation_integrable (hτ : IsStoppingTime 𝓕 τ) (T : ℝ≥0) :
    Integrable (cappedOccupation S τ T) μ :=
  (masked_state_integrable S τ hτ T).integral_prod_right.congr
    (ae_of_all _ fun ω => (cappedOccupation_eq_mask S τ T ω).symm)

theorem capped_drift (T : ℝ≥0) (ω : Ω) :
    (∫ s, (1 - S.process s ω) ∂timeMeasure_T (StoppingApproximation.cap T τ ω)) =
      (StoppingApproximation.cap T τ ω : ℝ) - cappedOccupation S τ T ω := by
  rw [integral_sub (integrable_const 1) (path_integrable S _ ω)]
  simp only [cappedOccupation]
  congr 1
  simp [integral_const, timeMeasure_T, measureReal_def, timeMeasure_Ioc]

variable (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (hτ : IsStoppingTime 𝓕 τ)
include hB hBc hnull hτ

/-- The actual capped SDE gives integrability and an exact mean balance. -/
theorem capped_balance (T : ℝ≥0) :
    Integrable (fun ω => S.process (StoppingApproximation.cap T τ ω) ω) μ ∧
      (∫ ω, S.process (StoppingApproximation.cap T τ ω) ω ∂μ) +
        (∫ ω, cappedOccupation S τ T ω ∂μ) =
          x + ∫ ω, (StoppingApproximation.cap T τ ω : ℝ) ∂μ := by
  have hnoise := capped_noise_integrable_centered hB hBm hBc hnull hτ T (S.diffusionClass T)
  have hcap := StoppingTimeFiniteMean.integrable_cap (μ := μ)
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl) T
  have hocc := cappedOccupation_integrable S τ hτ T
  have he : (fun ω => S.process (StoppingApproximation.cap T τ ω) ω) =ᵐ[μ]
      fun ω => x + (StoppingApproximation.cap T τ ω : ℝ) - cappedOccupation S τ T ω +
        itoContinuousMod T hBm (S.diffusionClass T) (StoppingApproximation.cap T τ ω) ω := by
    filter_upwards [S.equation T] with ω hω
    have h := hω _ (StoppingApproximation.cap_le T τ ω)
    rw [capped_drift] at h
    simpa only [add_sub_assoc] using h
  have hiX : Integrable (fun ω => x + (StoppingApproximation.cap T τ ω : ℝ)) μ :=
    (integrable_const x).add hcap
  have hiC : Integrable (fun ω => x + (StoppingApproximation.cap T τ ω : ℝ) -
      cappedOccupation S τ T ω) μ := hiX.sub hocc
  have hy := hiC.add hnoise.1
  refine ⟨hy.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add hiC hnoise.1,
    integral_sub hiX hocc, integral_add (integrable_const x) hcap, hnoise.2]
  simp

theorem capped_occupation_mean_le (T : ℝ≥0) :
    (∫ ω, cappedOccupation S τ T ω ∂μ) ≤
      x + ∫ ω, (StoppingApproximation.cap T τ ω : ℝ) ∂μ := by
  have h := (capped_balance S τ hB hBc hnull hτ T).2
  have hy : 0 ≤ ∫ ω, S.process (StoppingApproximation.cap T τ ω) ω ∂μ :=
    integral_nonneg fun ω => (S.positive _ ω).le
  linarith

/-- Finite extended mean, rather than integrability of an infinity-to-zero
representative alone, is the hypothesis that excludes infinite stopping times. -/
theorem integrable_stopping_time_bounds (hmean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤) :
    (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧
      Integrable (StoppingTimeFiniteMean.realTime τ) μ ∧
      Integrable (occupation S τ) μ ∧
      (∫ ω, occupation S τ ω ∂μ) ≤ x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ ∧
      Integrable (terminalState S τ) μ ∧
      (∫ ω, terminalState S τ ω ∂μ) ≤ x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ := by
  have htm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := (ae_lt_top htm hmean).mono fun _ h => h.ne
  have hi : Integrable (StoppingTimeFiniteMean.realTime τ) μ :=
    integrable_toReal_of_lintegral_ne_top htm.aemeasurable hmean
  have hcap_le (n : ℕ) : (∫ ω, (StoppingApproximation.cap n τ ω : ℝ) ∂μ) ≤
      ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ := by
    apply integral_mono_ae (StoppingTimeFiniteMean.integrable_cap htm n) hi
    filter_upwards [hf] with ω hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
    simp only [StoppingTimeFiniteMean.realTime, ← hs, WithTop.untopD_coe,
      StoppingApproximation.cap_of_coe n τ hs.symm]
    exact NNReal.coe_le_coe.mpr (min_le_left _ _)
  have hconv_occ : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => cappedOccupation S τ n ω)
      atTop (𝓝 (occupation S τ ω)) := by
    filter_upwards [hf] with ω hω
    apply tendsto_const_nhds.congr'
    exact (StoppingTimeFiniteMean.cap_eventually_eq hω).mono fun n hn => by
      simp only [cappedOccupation, occupation, hn]
  have hocc := CIRMomentBootstrap.integrable_and_mean_le_of_nonneg_limit
    (fun n => cappedOccupation_integrable S τ hτ n)
    (fun n => ae_of_all _ (cappedOccupation_nonneg S τ n))
    (fun n => (capped_occupation_mean_le S τ hB hBc hnull hτ n).trans
      (add_le_add le_rfl (hcap_le n)))
    (ae_of_all _ (occupation_nonneg S τ)) hconv_occ
  have hconv_x : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => S.process (StoppingApproximation.cap n τ ω) ω)
      atTop (𝓝 (terminalState S τ ω)) := by
    filter_upwards [hf] with ω hω
    apply tendsto_const_nhds.congr'
    exact (StoppingTimeFiniteMean.cap_eventually_eq hω).mono fun n hn => by
      simp only [terminalState, hn]
  have hxlim := CIRMomentBootstrap.integrable_and_mean_le_of_nonneg_limit
    (C := x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ)
    (fun n => (capped_balance S τ hB hBc hnull hτ n).1)
    (fun n => ae_of_all _ fun ω => (S.positive _ ω).le)
    (fun n => by
      have he := (capped_balance S τ hB hBc hnull hτ n).2
      have hn : 0 ≤ ∫ ω, cappedOccupation S τ n ω ∂μ :=
        integral_nonneg (cappedOccupation_nonneg S τ n)
      have hc := hcap_le n
      linarith)
    (ae_of_all _ fun ω => (S.positive _ ω).le) hconv_x
  exact ⟨hf, hi, hocc.1, hocc.2, hxlim.1, hxlim.2⟩

end ItoPort.CIRStoppingOccupation
