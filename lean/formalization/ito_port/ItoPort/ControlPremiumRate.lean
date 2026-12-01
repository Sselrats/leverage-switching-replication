import ItoPort.ControlCountRatePair
import Switching.PairPremiumRegularity

/-!
# Actual premium exposure and fixed-policy affine gains

Finite-menu exposure is genuinely integrable. Finite-horizon premium affinity
and nearby actual verification bounds squeeze its long-run expected average.
For an actual optimal pair policy this identifies the average leverage with
the analytic premium derivative, and gives its gain at every frozen-policy
premium. No Green formula, regeneration, or assumed occupation limit is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.ControlPremiumRate

open MeasureTheory ProbabilityTheory Filter Set Switching
open MathFin.ItoIntegralCLM
open ControlCountRate
open scoped NNReal ENNReal Topology BigOperators

section Policy
variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  {𝓕 : Filtration ℝ≥0 mΩ} {initial : Label}
  (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)

/-- Actual expected accumulated leverage, with no limiting occupation input. -/
def expectedExposure (level : Label → ℝ) (T : ℝ≥0) : ℝ :=
  ∫ z, level (p.process z.1 z.2) ∂(timeMeasure_T T).prod μ

theorem exposure_integrable (level : Label → ℝ) (T : ℝ≥0) :
    Integrable (fun z => level (p.process z.1 z.2)) ((timeMeasure_T T).prod μ) := by
  apply (integrable_const (∑ k, |level k|)).mono'
    ((measurable_of_countable level).comp p.process_measurable).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    simpa only [Real.norm_eq_abs, Function.comp_apply, Function.uncurry] using
      (Finset.single_le_sum (fun k _ => abs_nonneg (level k))
        (Finset.mem_univ (p.process z.1 z.2)))

/-- Fubini identifies exposure with the expected actual time integral. -/
theorem expectedExposure_eq (level : Label → ℝ) (T : ℝ≥0) :
    expectedExposure p level T =
      ∫ ω, ∫ t, level (p.process t ω) ∂timeMeasure_T T ∂μ :=
  integral_prod_symm _ (exposure_integrable p level T)

/-- Exact finite-horizon premium affinity for the same actual policy. -/
theorem payoff_premium_affine (level fee : Label → ℝ) (eta b cost : ℝ)
    (T : ℝ≥0)
    (hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) :
    payoff S p level fee b cost T = payoff S p level fee eta cost T +
      (b - eta) * expectedExposure p level T := by
  have hR (e : ℝ) := SwitchingRewardIntegrability.runningReward_integrable level fee e
    p.process_measurable S.measurable T (S.integrable_prod T)
  simp only [payoff, integral_sub (hR _) (hN.const_mul cost)]
  rw [SwitchingRewardIntegrability.integral_runningReward level fee b
    p.process_measurable S.measurable T (S.integrable_prod T),
    SwitchingRewardIntegrability.integral_runningReward level fee eta
    p.process_measurable S.measurable T (S.integrable_prod T)]
  have he : (fun z : ℝ≥0 × Ω =>
      SwitchingRewardIntegrability.rewardRate level fee b p.process S.process z.1 z.2) =
      fun z => SwitchingRewardIntegrability.rewardRate level fee eta p.process S.process z.1 z.2 +
        (b - eta) * level (p.process z.1 z.2) := by
    funext z
    simp only [SwitchingRewardIntegrability.rewardRate, OccupationPremium.reward, id_eq]
    ring
  have hRp : Integrable (fun z : ℝ≥0 × Ω =>
      SwitchingRewardIntegrability.rewardRate level fee eta p.process S.process z.1 z.2)
      ((timeMeasure_T T).prod μ) := by
    simpa only [Function.uncurry_def] using
      SwitchingRewardIntegrability.rewardRate_integrable_prod level fee eta
        p.process_measurable S.measurable T (S.integrable_prod T)
  rw [he, integral_add hRp ((exposure_integrable p level T).const_mul (b - eta)),
    integral_const_mul]
  unfold expectedExposure
  ring

/-- A genuine nearby finite-horizon envelope forces the expected exposure rate.
The final pair theorem below supplies this envelope from actual certificates. -/
theorem expectedExposure_rate_tendsto (level fee : Label → ℝ) (eta cost : ℝ)
    (hc : 0 ≤ cost) (V : ℝ → ℝ) {dV : ℝ} (hd : HasDerivAt V dV eta)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc p
      t.toNNReal / (t : EReal)) atTop (𝓝 (V eta : EReal)))
    (hupper : ∀ᶠ b in 𝓝 eta, ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, payoff S p level fee b cost t.toNNReal / t ≤ V b + e t) :
    Tendsto (fun t : ℝ => expectedExposure p level t.toNNReal / t)
      atTop (𝓝 dV) := by
  have h := rate_tendsto_of_cost_affine
    (fun b t => payoff S p level fee b cost t.toNNReal / t)
    (fun t => -(expectedExposure p level t.toNNReal / t)) V hd
    (payoff_average_tendsto S p level fee eta cost hc hN hopt) ?_ hupper
  · simpa only [neg_neg] using h.neg
  · intro b t
    rw [payoff_premium_affine S p level fee eta b cost _ (hN _)]
    ring

/-- Once actual exposure and nominal payoff converge, every fixed-policy
premium has this genuine expected-average limit, including negative premiums. -/
theorem average_affine_of_rate (level fee : Label → ℝ) (eta cost : ℝ)
    (hc : 0 ≤ cost) {g L : ℝ}
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc p
      t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)))
    (hL : Tendsto (fun t : ℝ => expectedExposure p level t.toNNReal / t) atTop (𝓝 L))
    (b : ℝ) :
    Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee b cost hc p
      t.toNNReal / (t : EReal)) atTop (𝓝 ((g + (b - eta) * L : ℝ) : EReal)) := by
  have hr := (payoff_average_tendsto S p level fee eta cost hc hN hopt).add
    (hL.const_mul (b - eta))
  have he := EReal.tendsto_coe.mpr hr
  apply he.congr
  intro t
  rw [finiteGain_eq_payoff S p level fee b cost hc _ (hN _), ← EReal.coe_div]
  congr 1
  rw [payoff_premium_affine S p level fee eta b cost _ (hN _)]
  ring

theorem gain_affine_of_rate (level fee : Label → ℝ) (eta cost : ℝ)
    (hc : 0 ≤ cost) {g L : ℝ}
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc p
      t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)))
    (hL : Tendsto (fun t : ℝ => expectedExposure p level t.toNNReal / t) atTop (𝓝 L))
    (b : ℝ) :
    CIRSwitchingControl.gain S level fee b cost hc p =
      ((g + (b - eta) * L : ℝ) : EReal) :=
  (average_affine_of_rate S p level fee eta cost hc hN hopt hL b).liminf_eq

end Policy

section Pair
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

include hnull

/-- Every nearby active premium has an actual roots-and-area certificate,
constructed from analytic activity rather than assumed root families. -/
theorem pair_upper_eventually {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta)
    {initial : Fin 2} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) :
    ∀ᶠ b in 𝓝 eta, ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ t in atTop,
        payoff S p (PairBandValue.levels i j) (fun _ => 0) b cost t.toNNReal / t ≤
          PairPremiumRegularity.value F cost i j b + e t := by
  filter_upwards [PairPremiumRegularity.active_eventually hF hc.le ha] with b hb
  obtain ⟨u, w, hu, hup, hpw, hueq, hweq, harea⟩ :=
    PairPremiumRegularity.exists_roots hF hc hi hij hb
  have hband : ActivePairHuber.Band F b cost i j
      (PairPremiumRegularity.value F cost i j b) u w :=
    ⟨hF, hb.1, hc, hij, by linarith, hu, hup, hpw, hueq, hweq, harea⟩
  exact ControlCountRatePair.pair_payoff_upper_error hBF hBmeas hBcont hnull
    F x hF hx hband p hN

/-- The same slope is the derivative of the actual stochastic pair value,
not only of its independently constructed balanced-measure counterpart. -/
theorem pair_value_hasDerivAt {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta) (initial : Fin 2) :
    HasDerivAt (fun b => (CIRSwitchingControl.value S (PairBandValue.levels i j)
      (fun _ => 0) b cost hc.le 𝓕 initial).toReal)
      (PairPremiumDerivative.bandSlope F i j
        (PairPremiumRegularity.lower F cost i j eta)
        (PairPremiumRegularity.upper F cost i j eta)) eta := by
  apply (PairPremiumRegularity.value_hasDerivAt hF hc hi hij ha).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ha.1] with b hb
  rw [PairControl.value_eq_measure hBF hBmeas hBcont hnull F x hF hx hb hi hij hc initial]
  simp only [EReal.toReal_coe, PairPremiumRegularity.value]

/-- Any actual expected-average optimizer has the analytic premium slope as
its actual expected mean leverage; count and average inputs are discharged by
the existence theorem below. -/
theorem pair_exposure_rate {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta)
    {initial : Fin 2} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S
      (PairBandValue.levels i j) (fun _ => 0) eta cost hc.le p t.toNNReal / (t : EReal))
      atTop (𝓝 (PairPremiumRegularity.value F cost i j eta : EReal))) :
    Tendsto (fun t : ℝ => expectedExposure p (PairBandValue.levels i j) t.toNNReal / t)
      atTop (𝓝 (PairPremiumDerivative.bandSlope F i j
        (PairPremiumRegularity.lower F cost i j eta)
        (PairPremiumRegularity.upper F cost i j eta))) := by
  exact expectedExposure_rate_tendsto S p _ _ eta cost hc.le _
    (PairPremiumRegularity.value_hasDerivAt hF hc hi hij ha) hN hopt
    (pair_upper_eventually hBF hBmeas hBcont hnull F x hF hx hc hi hij ha p hN)

/-- The stochastic expected leverage limit equals the leverage mass of the
actual analytic optimal occupation vector. This is a scalar identification;
no full stochastic occupation-measure convergence is asserted. -/
theorem pair_exposure_rate_meanLeverage {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta)
    {initial : Fin 2} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S
      (PairBandValue.levels i j) (fun _ => 0) eta cost hc.le p t.toNNReal / (t : EReal))
      atTop (𝓝 (PairPremiumRegularity.value F cost i j eta : EReal))) :
    Tendsto (fun t : ℝ => expectedExposure p (PairBandValue.levels i j) t.toNNReal / t)
      atTop (𝓝 (BalancedPremium.meanLeverage
        (PairBandValue.policy hF (PairPremiumRegularity.roots_spec hF hc hi hij ha).1
          ((PairPremiumRegularity.roots_spec hF hc hi hij ha).2.1.trans
            (PairPremiumRegularity.roots_spec hF hc hi hij ha).2.2.1))
        (PairBandValue.levels i j))) := by
  rw [PairPremiumDerivative.meanLeverage_eq_bandSlope]
  exact pair_exposure_rate hBF hBmeas hBcont hnull F x hF hx hc hi hij ha p hN hopt

/-- Actual active-pair policy with expected leverage convergence, every-premium
fixed-policy affine gain, and its supporting line for the full stochastic value.
All policy existence, count integrability, and limits are derived. -/
theorem exists_active_policy_affine {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (ha : PairPremiumRegularity.Active F cost i j eta) (initial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => expectedExposure p (PairBandValue.levels i j) t.toNNReal / t)
        atTop (𝓝 (PairPremiumDerivative.bandSlope F i j
          (PairPremiumRegularity.lower F cost i j eta)
          (PairPremiumRegularity.upper F cost i j eta))) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      ∀ b : ℝ,
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0) b cost hc.le p =
          ((PairPremiumRegularity.value F cost i j eta + (b - eta) *
            PairPremiumDerivative.bandSlope F i j
              (PairPremiumRegularity.lower F cost i j eta)
              (PairPremiumRegularity.upper F cost i j eta) : ℝ) : EReal) ∧
        ((PairPremiumRegularity.value F cost i j eta + (b - eta) *
            PairPremiumDerivative.bandSlope F i j
              (PairPremiumRegularity.lower F cost i j eta)
              (PairPremiumRegularity.upper F cost i j eta) : ℝ) : EReal) ≤
          CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
            b cost hc.le 𝓕 initial := by
  obtain ⟨u, w, hu, hup, hpw, hueq, hweq, harea⟩ :=
    PairPremiumRegularity.exists_roots hF hc hi hij ha
  have hb : ActivePairHuber.Band F eta cost i j
      (PairPremiumRegularity.value F cost i j eta) u w :=
    ⟨hF, ha.1, hc, hij, by linarith, hu, hup, hpw, hueq, hweq, harea⟩
  obtain ⟨p, hN, hopt, hgain0⟩ := PairControl.exists_attaining_band
    hBF hBmeas hBcont hnull F x hF hx hb initial
  have hL := pair_exposure_rate hBF hBmeas hBcont hnull F x hF hx hc hi hij ha p hN hopt
  refine ⟨p, hN, hL, hgain0.trans
    (PairControl.value_eq_of_band hBF hBmeas hBcont hnull F x hF hx hb initial).symm,
    fun b => ?_⟩
  have hgain := gain_affine_of_rate S p (PairBandValue.levels i j) (fun _ => 0)
    eta cost hc.le hN hopt hL b
  exact ⟨hgain, hgain ▸ CIRSwitchingControl.gain_le_value S
    (PairBandValue.levels i j) (fun _ => 0) b cost hc.le p⟩

/-- Parameter-only form covering every strictly active positive cost, including
the infinite-critical-cost regime. -/
theorem exists_optimal_active_affine {eta cost i j : ℝ}
    (hc : 0 < cost) (hi : 0 ≤ i) (hij : i < j)
    (heta : 0 < eta)
    (hactive : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta i j)
    (initial : Fin 2) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => expectedExposure p (PairBandValue.levels i j) t.toNNReal / t)
        atTop (𝓝 (PairPremiumDerivative.bandSlope F i j
          (PairPremiumRegularity.lower F cost i j eta)
          (PairPremiumRegularity.upper F cost i j eta))) ∧
      CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0)
        eta cost hc.le p = CIRSwitchingControl.value S (PairBandValue.levels i j)
          (fun _ => 0) eta cost hc.le 𝓕 initial ∧
      ∀ b : ℝ,
        CIRSwitchingControl.gain S (PairBandValue.levels i j) (fun _ => 0) b cost hc.le p =
          ((PairPremiumRegularity.value F cost i j eta + (b - eta) *
            PairPremiumDerivative.bandSlope F i j
              (PairPremiumRegularity.lower F cost i j eta)
              (PairPremiumRegularity.upper F cost i j eta) : ℝ) : EReal) ∧
        ((PairPremiumRegularity.value F cost i j eta + (b - eta) *
            PairPremiumDerivative.bandSlope F i j
              (PairPremiumRegularity.lower F cost i j eta)
              (PairPremiumRegularity.upper F cost i j eta) : ℝ) : EReal) ≤
          CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
            b cost hc.le 𝓕 initial := by
  obtain ⟨g, u, w, hg, hb⟩ := PairControl.exists_active_band hF heta hi hij hc hactive
  have hv := ActivePairMeasureValue.value_eq_of_roots hF heta hij hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.area_eq
  have ha : PairPremiumRegularity.Active F cost i j eta := by
    refine ⟨heta, ?_⟩
    change max (PairCost.meanReward eta i) (PairCost.meanReward eta j) <
      BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta
    rw [hv]
    exact hg.1
  exact exists_active_policy_affine hBF hBmeas hBcont hnull F x hF hx hc hi hij ha initial

end Pair
end ItoPort.ControlPremiumRate
