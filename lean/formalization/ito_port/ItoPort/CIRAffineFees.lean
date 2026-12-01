import ItoPort.PolicyInitializationGain

/-!
# Affine holding fees in the actual CIR control problem

The manuscript v6.4.3 permits fees `base + slope * level`. For every
actual admissible policy these are exactly a change of premium by `slope`
and a constant reward shift by `base`. The full extended-real objective
retains policies with infinite expected switching counts.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRAffineFees

open MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level : Label → ℝ) (eta base slope cost : ℝ)
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}

omit [Fintype Label] [MeasurableSingletonClass Label] in
/-- Affine holding fees change the actual selected reward pointwise. -/
theorem rewardRate_eq (p : Policy (μ := μ) 𝓕 initialLabel) (t : ℝ≥0) (ω : Ω) :
    SwitchingRewardIntegrability.rewardRate level (fun i => base + slope * level i)
      eta p.process S.process t ω =
    SwitchingRewardIntegrability.rewardRate level (fun _ => 0)
      (eta - slope) p.process S.process t ω - base := by
  simp only [SwitchingRewardIntegrability.rewardRate,
    Switching.OccupationPremium.reward, id_eq]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The deterministic finite-horizon reward shift follows from genuine
product integrability, not a totalized integral of a nonintegrable payoff. -/
theorem expected_runningReward_eq (p : Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    (∫ ω, SwitchingRewardIntegrability.runningReward level
      (fun i => base + slope * level i) eta p.process S.process T ω ∂μ) =
    (∫ ω, SwitchingRewardIntegrability.runningReward level (fun _ => 0)
      (eta - slope) p.process S.process T ω ∂μ) - base * (T : ℝ) := by
  rw [SwitchingRewardIntegrability.integral_runningReward _ _ _ p.process_measurable
    S.measurable T (S.integrable_prod T),
    SwitchingRewardIntegrability.integral_runningReward _ _ _ p.process_measurable
    S.measurable T (S.integrable_prod T)]
  have hr := SwitchingRewardIntegrability.rewardRate_integrable_prod level (fun _ => 0)
    (eta - slope) p.process_measurable S.measurable T (S.integrable_prod T)
  change Integrable (fun z : ℝ≥0 × Ω =>
    SwitchingRewardIntegrability.rewardRate level (fun _ => 0)
      (eta - slope) p.process S.process z.1 z.2) ((timeMeasure_T T).prod μ) at hr
  have he : (fun z : ℝ≥0 × Ω => SwitchingRewardIntegrability.rewardRate level
      (fun i => base + slope * level i) eta p.process S.process z.1 z.2) =
      fun z => SwitchingRewardIntegrability.rewardRate level (fun _ => 0)
        (eta - slope) p.process S.process z.1 z.2 - base := by
    funext z
    exact rewardRate_eq S level eta base slope p z.1 z.2
  rw [he, integral_sub hr (integrable_const _), integral_const]
  simp [Measure.real_def, Measure.prod_apply, timeMeasure_T, timeMeasure_Ioc, mul_comm]

/-- Exact extended finite-horizon identity, including infinite expected counts. -/
theorem finiteGain_eq (hc : 0 < cost) (p : Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    finiteGain S level (fun i => base + slope * level i) eta cost hc.le p T =
      finiteGain S level (fun _ => 0) (eta - slope) cost hc.le p T -
        ((base * (T : ℝ) : ℝ) : EReal) := by
  by_cases hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ
  · rw [CIRSwitchingControl.finiteGain_eq_integral _ _ _ _ _ _ _ _ hN,
      CIRSwitchingControl.finiteGain_eq_integral _ _ _ _ _ _ _ _ hN,
      ← EReal.coe_sub]
    congr 1
    rw [integral_sub
      (SwitchingRewardIntegrability.runningReward_integrable _ _ _ p.process_measurable
        S.measurable T (S.integrable_prod T)) (hN.const_mul cost),
      integral_sub
      (SwitchingRewardIntegrability.runningReward_integrable _ _ _ p.process_measurable
        S.measurable T (S.integrable_prod T)) (hN.const_mul cost),
      expected_runningReward_eq S level eta base slope p T]
    ring
  · have hNi := PolicyInitializationGain.count_lintegral_eq_top_of_not_integrable
      (SwitchingCount.measurable_count p.times p.times_measurable T) hN
    have hbot (fee : Label → ℝ) (premium : ℝ) :
        finiteGain S level fee premium cost hc.le p T = ⊥ :=
      ExtendedPayoff.expectation_payoff_eq_bot
        (SwitchingRewardIntegrability.runningReward_integrable _ _ _ p.process_measurable
          S.measurable T (S.integrable_prod T))
        (SwitchingCount.measurable_count p.times p.times_measurable T) hc hNi
    rw [hbot, hbot, EReal.bot_sub]

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
    [MeasurableSingletonClass Label] in
/-- Translation of a full extended-real liminf by a finite constant. -/
theorem liminf_add_real (f : ℝ → EReal) (a : ℝ) :
    liminf (fun t => (a : EReal) + f t) atTop = (a : EReal) + liminf f atTop := by
  have heq : ((fun _ : ℝ => (a : EReal)) + f) =
      (fun t => (a : EReal) + f t) := rfl
  rw [← heq]
  have hi : liminf (fun _ : ℝ => (a : EReal)) atTop = a :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (a : EReal)) atTop (𝓝 a)).liminf_eq
  have hs : limsup (fun _ : ℝ => (a : EReal)) atTop = a :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (a : EReal)) atTop (𝓝 a)).limsup_eq
  apply le_antisymm
  · have h := EReal.liminf_add_le (u := fun _ : ℝ => (a : EReal)) (v := f)
      (f := atTop) (Or.inl (by rw [hs]; exact EReal.coe_ne_bot a))
      (Or.inl (by rw [hs]; exact EReal.coe_ne_top a))
    simpa only [hs] using h
  · have h := EReal.le_liminf_add (u := fun _ : ℝ => (a : EReal)) (v := f)
      (f := atTop)
    simpa only [hi] using h

/-- Every actual policy has its fee-free effective-premium gain minus the
base fee, without a finite expected-count restriction. -/
theorem gain_eq (hc : 0 < cost) (p : Policy (μ := μ) 𝓕 initialLabel) :
    gain S level (fun i => base + slope * level i) eta cost hc.le p =
      gain S level (fun _ => 0) (eta - slope) cost hc.le p - (base : EReal) := by
  unfold gain
  rw [liminf_congr (show (fun t : ℝ =>
    finiteGain S level (fun i => base + slope * level i) eta cost hc.le p t.toNNReal /
      (t : EReal)) =ᶠ[atTop] fun t =>
      ((-base : ℝ) : EReal) +
        finiteGain S level (fun _ => 0) (eta - slope) cost hc.le p t.toNNReal /
          (t : EReal) from by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [finiteGain_eq S level eta base slope cost hc p t.toNNReal,
      Real.coe_toNNReal t ht.le, sub_eq_add_neg, add_comm,
      EReal.add_div_of_nonneg_right (by exact_mod_cast ht.le),
      ← EReal.coe_neg, ← EReal.coe_div]
    congr 1
    congr 1
    field_simp [ne_of_gt ht])]
  rw [liminf_add_real, EReal.coe_neg]
  simp only [sub_eq_add_neg]
  exact add_comm _ _

/-- The full supremum has the same fee reduction. All admissible policies,
including the minus-infinite-count branch, are retained on both sides. -/
theorem value_eq (hc : 0 < cost) (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) :
    value S level (fun i => base + slope * level i) eta cost hc.le 𝓕 initialLabel =
      value S level (fun _ => 0) (eta - slope) cost hc.le 𝓕 initialLabel -
        (base : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro p
    rw [gain_eq S level eta base slope cost hc p]
    simpa only [sub_eq_add_neg, add_comm] using add_le_add_right
      (gain_le_value S level (fun _ => 0) (eta - slope) cost hc.le p) (- (base : EReal))
  · apply (EReal.sub_le_iff_le_add
      (Or.inl (EReal.coe_ne_bot base)) (Or.inl (EReal.coe_ne_top base))).2
    apply iSup_le
    intro p
    have hp := gain_le_value S level (fun i => base + slope * level i)
      eta cost hc.le p
    rw [gain_eq S level eta base slope cost hc p] at hp
    exact (EReal.sub_le_iff_le_add
      (Or.inl (EReal.coe_ne_bot base)) (Or.inl (EReal.coe_ne_top base))).1 hp

/-- The very same indexed policy is optimal at the effective premium. -/
theorem optimal_iff (hc : 0 < cost) (p : Policy (μ := μ) 𝓕 initialLabel) :
    gain S level (fun i => base + slope * level i) eta cost hc.le p =
        value S level (fun i => base + slope * level i) eta cost hc.le 𝓕 initialLabel ↔
      gain S level (fun _ => 0) (eta - slope) cost hc.le p =
        value S level (fun _ => 0) (eta - slope) cost hc.le 𝓕 initialLabel := by
  rw [gain_eq S level eta base slope cost hc p,
    value_eq S level eta base slope cost hc 𝓕 initialLabel]
  constructor
  · intro h
    have he := congrArg (fun z : EReal => z + (base : EReal)) h
    simpa only [EReal.sub_add_cancel] using he
  · exact fun h => congrArg (fun z : EReal => z - (base : EReal)) h

end ItoPort.CIRAffineFees
