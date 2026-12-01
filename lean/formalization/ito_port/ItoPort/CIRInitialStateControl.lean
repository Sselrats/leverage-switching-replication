import ItoPort.PolicyInitializationGain
import ItoPort.CIRTimeBridge

/-!
# Stability of actual control values under integrable state perturbations
A uniform cumulative expected state distance preserves every policy's actual
extended-real long-run gain. Infinite expected switching counts are retained.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRInitialStateControl
open MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl SwitchingRewardIntegrability
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology
variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x y : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (R : CIRConstructedProcess.Solution (μ := μ) hBmeas F y)
  (level fee : Label → ℝ) (eta cost : ℝ)
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}

/-- Actual expected running-reward difference. -/
def rewardDifference (p : Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) : ℝ :=
  (∫ ω, runningReward level fee eta p.process S.process T ω ∂μ) -
    ∫ ω, runningReward level fee eta p.process R.process T ω ∂μ

/-- Actual product-time state distance. -/
def stateDistance (T : ℝ≥0) : ℝ :=
  ∫ z : ℝ≥0 × Ω, |S.process z.1 z.2 - R.process z.1 z.2| ∂(timeMeasure_T T).prod μ

omit [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label] in
theorem stateDistance_nonneg (T : ℝ≥0) : 0 ≤ stateDistance S R T :=
  integral_nonneg (fun _ => abs_nonneg _)

/-- A uniform finite-menu bound over all actual admissible policies. -/
theorem abs_rewardDifference_le (p : Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    |rewardDifference S R level fee eta p T| ≤ stateBound level * stateDistance S R T := by
  have hS := rewardRate_integrable_prod level fee eta p.process_measurable
    S.measurable T (S.integrable_prod T)
  have hR := rewardRate_integrable_prod level fee eta p.process_measurable
    R.measurable T (R.integrable_prod T)
  change Integrable (fun z : ℝ≥0 × Ω => rewardRate level fee eta p.process S.process z.1 z.2) ((timeMeasure_T T).prod μ) at hS
  change Integrable (fun z : ℝ≥0 × Ω => rewardRate level fee eta p.process R.process z.1 z.2) ((timeMeasure_T T).prod μ) at hR
  unfold rewardDifference
  rw [integral_runningReward _ _ _ p.process_measurable S.measurable T (S.integrable_prod T),
    integral_runningReward _ _ _ p.process_measurable R.measurable T (R.integrable_prod T),
    ← integral_sub hS hR]
  calc
    |∫ z : ℝ≥0 × Ω, rewardRate level fee eta p.process S.process z.1 z.2 -
        rewardRate level fee eta p.process R.process z.1 z.2 ∂(timeMeasure_T T).prod μ| ≤
      ∫ z : ℝ≥0 × Ω, |rewardRate level fee eta p.process S.process z.1 z.2 -
        rewardRate level fee eta p.process R.process z.1 z.2| ∂(timeMeasure_T T).prod μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z : ℝ≥0 × Ω, stateBound level *
        |S.process z.1 z.2 - R.process z.1 z.2| ∂(timeMeasure_T T).prod μ := by
      apply integral_mono (hS.sub hR).abs (((S.integrable_prod T).sub (R.integrable_prod T)).abs.const_mul _)
      intro z
      have hd : level (p.process z.1 z.2) ^ 2 / 2 ≤ stateBound level :=
        Finset.single_le_sum (fun i _ => div_nonneg (sq_nonneg (level i)) (by norm_num))
          (Finset.mem_univ _)
      have he : rewardRate level fee eta p.process S.process z.1 z.2 -
          rewardRate level fee eta p.process R.process z.1 z.2 =
          -(level (p.process z.1 z.2) ^ 2 / 2) *
            (S.process z.1 z.2 - R.process z.1 z.2) := by
        simp only [rewardRate, Switching.OccupationPremium.reward, id_eq]
        ring
      change |rewardRate level fee eta p.process S.process z.1 z.2 - rewardRate level fee eta p.process R.process z.1 z.2| ≤ stateBound level * |S.process z.1 z.2 - R.process z.1 z.2|
      rw [he, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ = stateBound level * stateDistance S R T := by
      rw [integral_const_mul]
      rfl

/-- The exact real perturbation identity also covers infinite expected counts. -/
theorem finiteGain_eq (hc : 0 < cost) (p : Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    finiteGain S level fee eta cost hc.le p T =
      (rewardDifference S R level fee eta p T : EReal) + finiteGain R level fee eta cost hc.le p T := by
  by_cases hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ
  · rw [CIRSwitchingControl.finiteGain_eq_integral _ _ _ _ _ _ _ _ hN,
      CIRSwitchingControl.finiteGain_eq_integral _ _ _ _ _ _ _ _ hN, ← EReal.coe_add]
    congr 1
    rw [integral_sub (runningReward_integrable _ _ _ p.process_measurable S.measurable T
      (S.integrable_prod T)) (hN.const_mul cost),
      integral_sub (runningReward_integrable _ _ _ p.process_measurable R.measurable T
      (R.integrable_prod T)) (hN.const_mul cost)]
    unfold rewardDifference
    ring
  · have hNi := PolicyInitializationGain.count_lintegral_eq_top_of_not_integrable
      (SwitchingCount.measurable_count p.times p.times_measurable T) hN
    have hbotS : finiteGain S level fee eta cost hc.le p T = ⊥ :=
      ExtendedPayoff.expectation_payoff_eq_bot
        (runningReward_integrable _ _ _ p.process_measurable S.measurable T (S.integrable_prod T))
        (SwitchingCount.measurable_count p.times p.times_measurable T) hc hNi
    have hbotR : finiteGain R level fee eta cost hc.le p T = ⊥ :=
      ExtendedPayoff.expectation_payoff_eq_bot
        (runningReward_integrable _ _ _ p.process_measurable R.measurable T (R.integrable_prod T))
        (SwitchingCount.measurable_count p.times p.times_measurable T) hc hNi
    rw [hbotS, hbotR]
    simp

/-- Uniform cumulative distance makes the normalized discrepancy vanish. -/
theorem rewardDifference_div_tendsto {C : ℝ} (hC : ∀ T, stateDistance S R T ≤ C)
    (p : Policy (μ := μ) 𝓕 initialLabel) :
    Tendsto (fun t : ℝ => rewardDifference S R level fee eta p t.toNNReal / t)
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' (eventually_gt_atTop (0 : ℝ) |>.mono fun t ht => ?_)
    (tendsto_id.const_div_atTop (stateBound level * C))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right
    ((abs_rewardDifference_le S R level fee eta p t.toNNReal).trans
      (mul_le_mul_of_nonneg_left (hC t.toNNReal) (stateBound_nonneg level))) ht.le

/-- Every admissible policy has the same extended-real gain. -/
theorem gain_eq {C : ℝ} (hC : ∀ T, stateDistance S R T ≤ C) (hc : 0 < cost)
    (p : Policy (μ := μ) 𝓕 initialLabel) :
    gain S level fee eta cost hc.le p = gain R level fee eta cost hc.le p := by
  unfold gain
  rw [liminf_congr (show (fun t : ℝ => finiteGain S level fee eta cost hc.le p t.toNNReal /
      (t : EReal)) =ᶠ[atTop] fun t =>
        ((rewardDifference S R level fee eta p t.toNNReal / t : ℝ) : EReal) +
          finiteGain R level fee eta cost hc.le p t.toNNReal / (t : EReal) from by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [finiteGain_eq S R level fee eta cost hc p t.toNNReal,
      EReal.add_div_of_nonneg_right (by exact_mod_cast ht.le), EReal.coe_div])]
  exact PolicyInitializationGain.liminf_add_vanishing_real
    (rewardDifference_div_tendsto S R level fee eta hC p)

/-- Equality of the full control supremum. -/
theorem value_eq {C : ℝ} (hC : ∀ T, stateDistance S R T ≤ C) (hc : 0 < cost)
    (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) :
    value S level fee eta cost hc.le 𝓕 initialLabel = value R level fee eta cost hc.le 𝓕 initialLabel := by
  apply iSup_congr
  intro p
  exact gain_eq S R level fee eta cost hC hc p

end ItoPort.CIRInitialStateControl
