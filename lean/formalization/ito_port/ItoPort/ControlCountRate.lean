import ItoPort.AdjacentControlAsymptotics
import ItoPort.CalibratedPolicyGain
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual expected switching rates from finite-horizon cost comparisons

The comparison uses a fixed policy at nearby costs. Its expected payoff is
affine in cost, and a genuine finite-horizon verification bound controls the
upper limit at each nearby cost. A derivative of the optimal value then
squeezes the actual expected intervention count per unit time. A liminf gain
bound alone is not used as a substitute for this finite-horizon bound.
-/

noncomputable section
namespace ItoPort.ControlCountRate

open MeasureTheory ProbabilityTheory Filter Set Switching
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators

/-- A deterministic envelope argument with a finite-horizon upper error that
really tends to zero. The conclusion is not a premise about the count. -/
theorem rate_tendsto_of_cost_affine
    (A : ℝ → ℝ → ℝ) (Q V : ℝ → ℝ) {c dV : ℝ}
    (hd : HasDerivAt V dV c)
    (hopt : Tendsto (A c) atTop (𝓝 (V c)))
    (haff : ∀ d t, A d t = A c t + (c - d) * Q t)
    (hupper : ∀ᶠ d in 𝓝 c, ∃ e : ℝ → ℝ,
      Tendsto e atTop (𝓝 0) ∧ ∀ᶠ t in atTop, A d t ≤ V d + e t) :
    Tendsto Q atTop (𝓝 (-dV)) := by
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hs : ∀ᶠ d in 𝓝[>] c, slope V c d < -a :=
      hright.eventually (eventually_lt_nhds (by linarith))
    have hside : ∀ᶠ d in 𝓝[>] c, c < d := self_mem_nhdsWithin
    obtain ⟨d, hu, hdc, hs⟩ :=
      ((hupper.filter_mono nhdsWithin_le_nhds).and
        (hside.and hs)).exists
    obtain ⟨e, he, hbound⟩ := hu
    have hden : 0 < d - c := sub_pos.mpr hdc
    have hlim : Tendsto (fun t => (A c t - V d - e t) / (d - c)) atTop
        (𝓝 ((V c - V d) / (d - c))) := by
      simpa using ((hopt.sub_const (V d)).sub he).div_const (d - c)
    have hlt : a < (V c - V d) / (d - c) := by
      rw [slope_def_field] at hs
      have hneg : (V c - V d) / (d - c) = -((V d - V c) / (d - c)) := by ring
      rw [hneg]
      linarith
    filter_upwards [hlim.eventually (eventually_gt_nhds hlt), hbound] with t ht hb
    apply ht.trans_le
    apply (div_le_iff₀ hden).mpr
    rw [haff d t] at hb
    nlinarith
  · intro b hb
    have hs : ∀ᶠ d in 𝓝[<] c, -b < slope V c d :=
      hleft.eventually (eventually_gt_nhds (by linarith))
    have hside : ∀ᶠ d in 𝓝[<] c, d < c := self_mem_nhdsWithin
    obtain ⟨d, hu, hdc, hs⟩ :=
      ((hupper.filter_mono nhdsWithin_le_nhds).and
        (hside.and hs)).exists
    obtain ⟨e, he, hbound⟩ := hu
    have hden : 0 < c - d := sub_pos.mpr hdc
    have hlim : Tendsto (fun t => (V d + e t - A c t) / (c - d)) atTop
        (𝓝 ((V d - V c) / (c - d))) := by
      simpa using ((he.const_add (V d)).sub hopt).div_const (c - d)
    have hlt : (V d - V c) / (c - d) < b := by
      rw [slope_def_field] at hs
      have hneg : (V d - V c) / (c - d) = -((V d - V c) / (d - c)) := by
        rw [← neg_sub c d, div_neg]
        simp only [neg_neg]
      rw [hneg]
      linarith
    filter_upwards [hlim.eventually (eventually_lt_nhds hlt), hbound] with t ht hbt
    apply lt_of_le_of_lt _ ht
    apply (le_div_iff₀ hden).mpr
    rw [haff d t] at hbt
    nlinarith

section Policy

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}
  (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel)

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
/-- Expected actual positive-index interventions at the deterministic horizon. -/
def expectedCount (T : ℝ≥0) : ℝ := ∫ ω, (SwitchingCount.count p.times T ω : ℝ) ∂μ

/-- The ordinary real expected payoff, used only with proved count integrability
when identifying it with the one-sided extended objective. -/
def payoff (level fee : Label → ℝ) (eta cost : ℝ) (T : ℝ≥0) : ℝ :=
  ∫ ω, SwitchingRewardIntegrability.runningReward level fee eta p.process S.process T ω -
    cost * (SwitchingCount.count p.times T ω : ℝ) ∂μ

/-- Changing only the charged cost leaves the actual policy and its count fixed. -/
theorem payoff_cost_affine (level fee : Label → ℝ) (eta c d : ℝ) (T : ℝ≥0)
    (hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) :
    payoff S p level fee eta d T =
      payoff S p level fee eta c T + (c - d) * expectedCount p T := by
  have hR := SwitchingRewardIntegrability.runningReward_integrable level fee eta
    p.process_measurable S.measurable T (S.integrable_prod T)
  simp only [payoff, expectedCount, integral_sub hR (hN.const_mul d),
    integral_sub hR (hN.const_mul c), integral_const_mul]
  ring

/-- Actual count integrability identifies the real payoff with the original
extended expectation; no separate expected-payoff identity is assumed. -/
theorem finiteGain_eq_payoff (level fee : Label → ℝ) (eta cost : ℝ) (hc : 0 ≤ cost)
    (T : ℝ≥0) (hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) :
    CIRSwitchingControl.finiteGain S level fee eta cost hc p T =
      (payoff S p level fee eta cost T : EReal) :=
  CIRSwitchingControl.finiteGain_eq_integral S level fee eta cost hc p T hN

/-- The genuine full-policy finite-horizon upper bound retains its actual
terminal bias. It follows from finite-index Itô identities and integrable
counts, not from an asymptotic liminf gain bound. -/
theorem payoff_le_with_boundary (level fee : Label → ℝ) (eta cost : ℝ)
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C)
    {g : ℝ}
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hfinite : StochasticVerificationLimit.FiniteIdentity
      (μ := μ) p.times p.labels S.process u L)
    (hgenerator : ∀ T, ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (S.process z.1 z.2) +
        OccupationPremium.reward level fee id eta i (S.process z.1 z.2) ≤ g)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) (T : ℝ≥0) :
    payoff S p level fee eta cost T ≤ g * T + u initialLabel x -
      ∫ ω, u (p.process T ω) (S.process T ω) ∂μ := by
  obtain ⟨K, _, hgrowth⟩ := CIRConstructedMean.finite_family_linear_growth u hdiff hslope
  have hR : ∀ i, Measurable (OccupationPremium.reward level fee id eta i) := by
    intro i
    exact measurable_const.sub (measurable_id.const_mul _)
  have hb := StochasticVerificationLimit.full_expected_payoff_le p.times
    (p.ordered.and p.no_accumulation) p.labels p.times_measurable p.labels_measurable
    S.process S.measurable S.positive T (S.integrable _) (S.integrable_prod _)
    u L (OccupationPremium.reward level fee id eta) hu hR
    (fun i y hy => by simpa only [abs_of_pos hy] using hgrowth i y hy)
    (fun i y _ => StochasticVerificationLimit.reward_linear_growth level fee eta i y)
    (hN T) (hfinite.rate_integrable T) (hfinite.jump_integrable T) (hfinite.identity T)
    (hgenerator T) (fun m => ae_of_all _ (fun ω n _ =>
      hstrip (p.labels (n - 1) ω) (p.labels n ω)
        (S.process (SwitchingTelescoping.eventTime p.times n ω) ω) (S.positive _ _)))
  have hinitial : (∫ ω, u (p.labels 0 ω) (S.process 0 ω) ∂μ) = u initialLabel x := by
    simp only [p.initial_label, S.initial, integral_const, probReal_univ, one_smul]
  simpa only [payoff, CIRSwitchingControl.Policy.process,
    SwitchingRewardIntegrability.runningReward, SwitchingRewardIntegrability.rewardRate,
    CalibratedSwitchingLimit.timeIntegral, hinitial] using hb

/-- A real asymptotic upper bound with a proved vanishing terminal correction.
The correction uses the constructed CIR's uniform first moment. -/
theorem exists_payoff_upper_error (level fee : Label → ℝ) (eta cost : ℝ)
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C)
    {g : ℝ}
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hfinite : StochasticVerificationLimit.FiniteIdentity
      (μ := μ) p.times p.labels S.process u L)
    (hgenerator : ∀ T, ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (S.process z.1 z.2) +
        OccupationPremium.reward level fee id eta i (S.process z.1 z.2) ≤ g)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ t in atTop,
      payoff S p level fee eta cost t.toNNReal / t ≤ g + e t := by
  refine ⟨fun t => (u initialLabel x -
    ∫ ω, u (p.process t.toNNReal ω) (S.process t.toNNReal ω) ∂μ) / t,
    CalibratedPolicyGain.bias_boundary_tendsto_zero S p u hu hdiff hslope, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hb := payoff_le_with_boundary S p level fee eta cost u L hu hdiff hslope
    hN hfinite hgenerator hstrip t.toNNReal
  rw [Real.coe_toNNReal t ht.le] at hb
  apply (div_le_iff₀ ht).mpr
  calc
    _ ≤ g * t + u initialLabel x -
        ∫ ω, u (p.process t.toNNReal ω) (S.process t.toNNReal ω) ∂μ := hb
    _ = _ := by field_simp; ring

/-- The actual extended-objective limit becomes a real payoff limit once
actual counts are proved integrable. -/
theorem payoff_average_tendsto (level fee : Label → ℝ) (eta cost : ℝ)
    (hc : 0 ≤ cost) {g : ℝ}
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc p
      t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal))) :
    Tendsto (fun t : ℝ => payoff S p level fee eta cost t.toNNReal / t) atTop (𝓝 g) := by
  apply EReal.tendsto_coe.mp
  convert hopt using 1
  ext t
  rw [finiteGain_eq_payoff S p level fee eta cost hc _ (hN _), EReal.coe_div]

/-- Actual expected intervention counts are squeezed by nearby finite-horizon
cost comparisons. The explicit upper-error input is discharged by the
certificate adapter above, rather than by a liminf bound. -/
theorem expectedCount_rate_tendsto (level fee : Label → ℝ) (eta cost : ℝ)
    (hc : 0 ≤ cost) (V : ℝ → ℝ) {dV : ℝ} (hd : HasDerivAt V dV cost)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hopt : Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc p
      t.toNNReal / (t : EReal)) atTop (𝓝 (V cost : EReal)))
    (hupper : ∀ᶠ d in 𝓝 cost, ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, payoff S p level fee eta d t.toNNReal / t ≤ V d + e t) :
    Tendsto (fun t : ℝ => expectedCount p t.toNNReal / t) atTop (𝓝 (-dV)) := by
  apply rate_tendsto_of_cost_affine
    (fun d t => payoff S p level fee eta d t.toNNReal / t) _ V hd
    (payoff_average_tendsto S p level fee eta cost hc hN hopt) ?_ hupper
  intro d t
  rw [payoff_cost_affine S p level fee eta cost d _ (hN _)]
  ring

end Policy

section Adjacent

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

variable {N : ℕ} {eta cost : ℝ} {level : Fin (N + 1) → ℝ}
  {u w δ : Fin N → ℝ} {initialLabel : Fin (N + 1)}

include hnull

/-- The actual adjacent certificate supplies the finite-horizon upper error
for every fixed admissible policy with integrable counts. No value or Itô
identity is assumed. -/
theorem adjacent_payoff_upper_error
    (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ t in atTop,
      payoff S p level (fun _ => 0) eta cost t.toNNReal / t ≤
        SmallCostAdjacentLower.incrementSum F eta level cost + e t := by
  obtain ⟨R⟩ := AdjacentControlUpper.bias_regularity F hF heta hc hnonneg hlevel hb
  obtain ⟨D, K, C, hK, _, _, hbias, _, _, hstrip, _⟩ :=
    AdjacentStochasticCertificate.criteria_certificate hF heta hc hnonneg hlevel hb
  apply exists_payoff_upper_error S p level (fun _ => 0) eta cost
    (AdjacentHuberFamily.bias F eta cost level
      (SmallCostAdjacentLower.pairValue F eta level cost) u w)
    (fun i => GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level
      (SmallCostAdjacentLower.pairValue F eta level cost) u w i))
    (fun i => (AdjacentHuberFamily.bias_C1 hF hc hb.roots i).continuous.measurable)
    (fun i y _ => (AdjacentHuberFamily.bias_C1 hF hc hb.roots i).differentiable one_ne_zero y)
    (fun i => ⟨K, hK, fun y hy => (hbias i y hy).1⟩) hN
    (CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p)
  · intro T
    filter_upwards [AdjacentStochasticCertificate.criteria_generator_le_product_ae
      hBF.toIsPreBrownianReal hBmeas hBcont x hF hx heta hc hnonneg hlevel hb T] with z hz
    intro i
    simpa only [AdjacentControlUpper.reward_eq, CIRConstructedProcess.construct] using hz i
  · exact fun i j y _ => hstrip i j y

/-- At every sufficiently small positive cost, an actual optimal adjacent
policy has the asserted expected intervention frequency. Initial alignment
switches are included in its count. All finite-horizon identities, nearby
cost bounds, value differentiation, and count integrability are derived. -/
theorem exists_cost_interval_optimal_adjacent_rate
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost (hc : 0 < cost), cost < cost₀ →
      ∀ initialLabel : Fin (N + 1),
      ∃ u w δ : Fin N → ℝ, SmallCostAdjacentCriteria.Bands F eta level cost u w δ ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
        CIRSwitchingControl.gain S level (fun _ => 0) eta cost hc.le p =
          CIRSwitchingControl.value S level (fun _ => 0) eta cost hc.le 𝓕 initialLabel ∧
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop
          (𝓝 (SmallCostAdjacentLower.incrementSum F eta level cost : EReal)) ∧
        (∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
          (p.labels n ω).val = (p.labels (n - 1) ω).val + 1 ∨
          (p.labels (n - 1) ω).val = (p.labels n ω).val + 1) ∧
        Tendsto (fun t : ℝ => (∫ ω, (SwitchingCount.count p.times t.toNNReal ω : ℝ) ∂μ) / t)
          atTop (𝓝 (∑ r, 2 / CycleNumerator.duration F (u r) (w r))) := by
  obtain ⟨cost₀, hc₀, hbands⟩ :=
    SmallCostAdjacentCriteria.exists_cost_interval hF heta hnonneg hlevel
  refine ⟨cost₀, hc₀, fun cost hc hs initialLabel => ?_⟩
  obtain ⟨u, w, δ, hb⟩ := hbands cost hc hs
  obtain ⟨p, hg, hN, havg, hadj⟩ := AdjacentControl.exists_optimal_adjacent
    hBF hBmeas hBcont hnull F x hF hx heta hc hnonneg hlevel hb initialLabel
  refine ⟨u, w, δ, hb, p, hg, hN, havg, hadj, ?_⟩
  have hd := AdjacentCostDerivative.incrementSum_hasDerivAt hF heta hc hnonneg hlevel hb.optimal
  have hrate := expectedCount_rate_tendsto S p level (fun _ => 0) eta cost hc.le
    (SmallCostAdjacentLower.incrementSum F eta level) hd hN havg
  apply (by simpa only [expectedCount, neg_neg] using hrate : _ → _)
  filter_upwards [eventually_gt_nhds hc, eventually_lt_nhds hs] with d hd0 hds
  obtain ⟨u', w', δ', hb'⟩ := hbands d hd0 hds
  exact adjacent_payoff_upper_error hBF hBmeas hBcont hnull F x hF hx
    heta hd0 hnonneg hlevel hb' p hN

end Adjacent

end ItoPort.ControlCountRate
