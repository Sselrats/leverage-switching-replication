import ItoPort.CIRSwitchingControl

/-!
# Actual long-run gain of permanent holding

The constructed CIR mean and genuine product integrability identify the
expected accumulated reward. The finite-horizon transient is an actual
terminal-state boundary term, which vanishes after division by time.
No ergodic or stationary-law assumption is used.
-/

noncomputable section
namespace ItoPort.CIRHoldingGain

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)

omit [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label] in
/-- The expected occupation integral is determined by the proved CIR mean. -/
theorem integral_mean (T : ℝ≥0) :
    (∫ t, (∫ ω, S.process t ω ∂μ) ∂timeMeasure_T T) =
      (T : ℝ) + x - ∫ ω, S.process T ω ∂μ := by
  have he : (fun t : ℝ≥0 => ∫ ω, S.process t ω ∂μ) =
      fun t : ℝ≥0 => CIRMean.meanCurve x (t : ℝ) := funext S.mean
  rw [he, ← CIRTimeBridge.intervalIntegral_eq]
  have hv := CIRMean.meanCurve_volterra x T
  rw [intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable 0 (T : ℝ))
    ((CIRMean.meanCurve_continuous x).intervalIntegrable 0 T),
    intervalIntegral.integral_const] at hv
  simp only [sub_zero, smul_eq_mul, mul_one] at hv
  have hm := S.mean T
  change (∫ ω, S.process T ω ∂μ) = CIRMean.meanCurve x T at hm
  linarith

variable (level fee : Label → ℝ) (eta cost : ℝ) (hcost : 0 ≤ cost)
  (𝓕 : Filtration ℝ≥0 mΩ) (i : Label)

set_option backward.isDefEq.respectTransparency false in
/-- Exact finite-time expected gain of the genuine no-intervention policy. -/
theorem finiteGain_hold (T : ℝ≥0) :
    CIRSwitchingControl.finiteGain S level fee eta cost hcost
        (CIRSwitchingControl.Policy.hold 𝓕 i) T =
      (((level i * eta - fee i - level i ^ 2 / 2) * (T : ℝ) +
        level i ^ 2 / 2 * ((∫ ω, S.process T ω ∂μ) - x) : ℝ) : EReal) := by
  have hN : Integrable (fun ω =>
      (SwitchingCount.count (CIRSwitchingControl.Policy.hold (μ := μ) 𝓕 i).times T ω : ℝ)) μ := by
    simpa only [CIRSwitchingControl.Policy.hold_count, Nat.cast_zero] using
      (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) μ)
  rw [CIRSwitchingControl.finiteGain_eq_integral S level fee eta cost hcost _ T hN]
  simp only [CIRSwitchingControl.Policy.hold_count, Nat.cast_zero, mul_zero, sub_zero]
  congr 1
  rw [SwitchingRewardIntegrability.integral_runningReward level fee eta
    (CIRSwitchingControl.Policy.hold 𝓕 i).process_measurable S.measurable T
    (S.integrable_prod T)]
  have hr := SwitchingRewardIntegrability.rewardRate_integrable_prod level fee eta
    (CIRSwitchingControl.Policy.hold (μ := μ) 𝓕 i).process_measurable
    S.measurable T (S.integrable_prod T)
  rw [integral_prod (fun z : ℝ≥0 × Ω =>
    SwitchingRewardIntegrability.rewardRate level fee eta
      (CIRSwitchingControl.Policy.hold 𝓕 i).process S.process z.1 z.2) hr]
  have hi : (fun t : ℝ≥0 => ∫ ω,
      SwitchingRewardIntegrability.rewardRate level fee eta
        (CIRSwitchingControl.Policy.hold (μ := μ) 𝓕 i).process S.process t ω ∂μ) =
      fun t => level i * eta - fee i - level i ^ 2 / 2 * ∫ ω, S.process t ω ∂μ := by
    funext t
    simp only [SwitchingRewardIntegrability.rewardRate, CIRSwitchingControl.Policy.hold_process,
      Switching.OccupationPremium.reward, id_eq]
    rw [integral_sub (integrable_const _) ((S.integrable t).const_mul _),
      integral_const_mul, integral_const]
    simp
  have hmI : Integrable (fun t : ℝ≥0 => ∫ ω, S.process t ω ∂μ) (timeMeasure_T T) :=
    (S.integrable_prod T).integral_prod_left
  rw [hi, integral_sub (integrable_const _)
    (hmI.const_mul (level i ^ 2 / 2)),
    integral_const_mul, integral_mean S T]
  have hc : (∫ _t : ℝ≥0, (level i * eta - fee i) ∂timeMeasure_T T) =
      (T : ℝ) * (level i * eta - fee i) := by
    simp [integral_const, Measure.real_def, timeMeasure_T, timeMeasure_Ioc]
  rw [hc]
  ring

/-- Permanent holding has its stated baseline gain for every positive initial
state of the constructed process, with no stationary initialization. -/
theorem average_hold_tendsto :
    Tendsto (fun t : ℝ =>
      CIRSwitchingControl.finiteGain S level fee eta cost hcost
        (CIRSwitchingControl.Policy.hold 𝓕 i) t.toNNReal / (t : EReal))
      atTop (𝓝 ((level i * eta - fee i - level i ^ 2 / 2 : ℝ) : EReal)) := by
  have hb : Tendsto (fun t : ℝ =>
      (x - ∫ ω, S.process t.toNNReal ω ∂μ) / t) atTop (𝓝 0) := by
    apply Switching.ExpectedBiasBoundary.expected_boundary_tendsto_zero
      (X := fun t : ℝ => S.process t.toNNReal)
      (Y := fun t : ℝ => S.process t.toNNReal) (K := 1) (C := max 1 x)
      (by norm_num) (fun t _ => S.integrable t.toNNReal)
      (fun t _ => (S.integrable t.toNNReal).aestronglyMeasurable) ?_ ?_ x
    · intro t _
      exact ae_of_all _ (fun ω => by
        rw [abs_of_pos (S.positive t.toNNReal ω)]
        linarith)
    · intro t _
      calc
        (∫ ω, S.process t.toNNReal ω ∂μ) =
            ∫ ω, |S.process t.toNNReal ω| ∂μ :=
          integral_congr_ae (ae_of_all _ (fun ω => (abs_of_pos (S.positive _ ω)).symm))
        _ ≤ max 1 x := S.uniform_abs_mean _
  have hr := (tendsto_const_nhds (x := level i * eta - fee i - level i ^ 2 / 2)).sub
    (hb.const_mul (level i ^ 2 / 2))
  simp only [mul_zero, sub_zero] at hr
  apply (EReal.tendsto_coe.mpr hr).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [finiteGain_hold S level fee eta cost hcost 𝓕 i,
    ← EReal.coe_div, Real.coe_toNNReal t ht.le]
  congr 1
  field_simp [ne_of_gt ht]
  ring

theorem gain_hold :
    CIRSwitchingControl.gain S level fee eta cost hcost
        (CIRSwitchingControl.Policy.hold 𝓕 i) =
      ((level i * eta - fee i - level i ^ 2 / 2 : ℝ) : EReal) :=
  (average_hold_tendsto S level fee eta cost hcost 𝓕 i).liminf_eq

theorem holding_le_value :
    ((level i * eta - fee i - level i ^ 2 / 2 : ℝ) : EReal) ≤
      CIRSwitchingControl.value S level fee eta cost hcost 𝓕 i := by
  rw [← gain_hold S level fee eta cost hcost 𝓕 i]
  exact CIRSwitchingControl.gain_le_value S level fee eta cost hcost _

end ItoPort.CIRHoldingGain
