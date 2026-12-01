import ItoPort.CIRSwitchingControl
import ItoPort.AdjacentControl
import Switching.MenuSmallCostAsymptotic
import Switching.AdjacentCostDerivative

/-!
# Small-cost calculus for the actual stochastic switching value

The real-valued extension below uses the actual supremum over stopping-time
policies. At positive costs it is the real part of that same extended value.
Intermediate transfer lemmas explicitly retain eventual equality with the
adjacent increment sum. The final theorems discharge that equality using the
proved actual policy upper bound and adjacent-policy attainment.
-/

noncomputable section
namespace ItoPort.AdjacentControlAsymptotics

open MeasureTheory ProbabilityTheory Set Filter
open Switching
open scoped NNReal ENNReal Topology BigOperators

variable {N : ℕ}

section RealValue

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}

/-- A real cost parameter is extended by its nonnegative part solely to
give ordinary one-variable derivatives a globally defined function. -/
def realValue (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (level : Fin (N + 1) → ℝ) (eta : ℝ)
    (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Fin (N + 1)) (cost : ℝ) : ℝ :=
  (CIRSwitchingControl.value S level (fun _ => 0) eta (max cost 0)
    (le_max_right cost 0) 𝓕 initialLabel).toReal

theorem realValue_eq_of_value_eq
    (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (level : Fin (N + 1) → ℝ) (eta : ℝ)
    (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Fin (N + 1))
    {cost g : ℝ} (hc : 0 ≤ cost)
    (hv : CIRSwitchingControl.value S level (fun _ => 0) eta cost hc 𝓕 initialLabel =
      (g : EReal)) :
    realValue S level eta 𝓕 initialLabel cost = g := by
  simpa only [realValue, max_eq_left hc, EReal.toReal_coe] using congrArg EReal.toReal hv

end RealValue

/-- The already proved balanced-measure value has this adjacent reduction
on a positive neighborhood of zero. This is a deterministic input to the
transfer, not an assertion about stopping-time policies. -/
theorem eventually_measure_value_eq_incrementSum
    {F eta : ℝ} {level : Fin (N + 1) → ℝ}
    (hF : 1 < F) (heta : 0 < eta)
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level) :
    (fun cost => BalancedPremium.value F N level (fun _ => 0) cost eta)
      =ᶠ[𝓝[>] (0 : ℝ)] SmallCostAdjacentLower.incrementSum F eta level := by
  filter_upwards [SmallCostAdjacentCriteria.eventually_bands hF heta hnonneg hlevel,
    self_mem_nhdsWithin] with cost hb hc
  obtain ⟨u, w, δ, hb⟩ := hb
  exact AdjacentMeasureValue.value_eq_incrementSum hF heta hc hnonneg hlevel hb

/-- Transfer of the sharp four-thirds remainder across a proved eventual
adjacent-value identity. The equality is deliberately explicit in this
intermediate lemma. -/
theorem value_remainder_isBigO_of_eventually_incrementSum
    {F eta : ℝ} {level : Fin (N + 1) → ℝ} (V : ℝ → ℝ)
    (hF : 1 < F) (heta : 0 < eta)
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hV : V =ᶠ[𝓝[>] (0 : ℝ)] SmallCostAdjacentLower.incrementSum F eta level) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun cost => V cost -
        ((∫ y, MenuFrictionlessValue.envelope eta level y ∂GammaMeasure.law F) -
          MenuSmallCostAsymptotic.coefficient F eta level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
  apply (MenuSmallCostAsymptotic.value_remainder_isBigO hF heta hnonneg hlevel).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_measure_value_eq_incrementSum hF heta hnonneg hlevel, hV]
    with cost hm hv
  rw [hm, hv]

/-- The leading two-thirds coefficient is transferred independently of
the stronger remainder estimate. -/
theorem deficit_div_cost_pow_tendsto_of_eventually_incrementSum
    {F eta : ℝ} {level : Fin (N + 1) → ℝ} (V : ℝ → ℝ)
    (hF : 1 < F) (heta : 0 < eta)
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hV : V =ᶠ[𝓝[>] (0 : ℝ)] SmallCostAdjacentLower.incrementSum F eta level) :
    Tendsto (fun cost =>
      ((∫ y, MenuFrictionlessValue.envelope eta level y ∂GammaMeasure.law F) -
        V cost) / cost ^ (2 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (MenuSmallCostAsymptotic.coefficient F eta level)) := by
  apply (MenuSmallCostAsymptotic.totalDeficit_div_cost_pow_tendsto
    hF heta hnonneg hlevel).congr'
  filter_upwards [eventually_measure_value_eq_incrementSum hF heta hnonneg hlevel, hV]
    with cost hm hv
  simp only [MenuSmallCostAsymptotic.totalDeficit, hm, hv]

/-- Differentiation uses local exact equality at a positive cost, rather
than differentiating an asymptotic remainder. -/
theorem hasDerivAt_of_eventually_incrementSum
    {F eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w : Fin N → ℝ}
    (V : ℝ → ℝ) (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentLower.OptimalBands F eta level cost u w)
    (hV : V =ᶠ[𝓝 cost] SmallCostAdjacentLower.incrementSum F eta level) :
    HasDerivAt V (-(∑ r, 2 / CycleNumerator.duration F (u r) (w r))) cost :=
  (AdjacentCostDerivative.incrementSum_hasDerivAt hF heta hc hnonneg hlevel hb).congr_of_eventuallyEq hV

/-- A bandwise exact-value theorem supplies both the local differentiable
identity and the small-cost expansion. This remains an explicit intermediate
adapter until the actual control-value theorem is instantiated below. -/
theorem small_cost_conclusions_of_bands
    {F eta : ℝ} {level : Fin (N + 1) → ℝ} (V : ℝ → ℝ)
    (hF : 1 < F) (heta : 0 < eta)
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hV : ∀ {cost : ℝ}, 0 < cost → ∀ {u w δ : Fin N → ℝ},
      SmallCostAdjacentCriteria.Bands F eta level cost u w δ →
        V cost = SmallCostAdjacentLower.incrementSum F eta level cost) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun cost => V cost -
        ((∫ y, MenuFrictionlessValue.envelope eta level y ∂GammaMeasure.law F) -
          MenuSmallCostAsymptotic.coefficient F eta level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (4 / 3 : ℝ)) ∧
      ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
        ∃ u w δ : Fin N → ℝ, SmallCostAdjacentCriteria.Bands F eta level cost u w δ ∧
          V cost = SmallCostAdjacentLower.incrementSum F eta level cost ∧
          HasDerivAt V (-(∑ r, 2 / CycleNumerator.duration F (u r) (w r))) cost ∧
          -deriv V cost = ∑ r, 2 / CycleNumerator.duration F (u r) (w r) := by
  have he : V =ᶠ[𝓝[>] (0 : ℝ)] SmallCostAdjacentLower.incrementSum F eta level := by
    filter_upwards [SmallCostAdjacentCriteria.eventually_bands hF heta hnonneg hlevel,
      self_mem_nhdsWithin] with cost hb hc
    obtain ⟨u, w, δ, hb⟩ := hb
    exact hV hc hb
  refine ⟨value_remainder_isBigO_of_eventually_incrementSum V hF heta hnonneg hlevel he, ?_⟩
  obtain ⟨cost₀, hcost₀, hbands⟩ :=
    SmallCostAdjacentCriteria.exists_cost_interval hF heta hnonneg hlevel
  refine ⟨cost₀, hcost₀, fun cost hc hs => ?_⟩
  obtain ⟨u, w, δ, hb⟩ := hbands cost hc hs
  have hevent : V =ᶠ[𝓝 cost] SmallCostAdjacentLower.incrementSum F eta level := by
    filter_upwards [eventually_gt_nhds hc, eventually_lt_nhds hs] with c hc' hs'
    obtain ⟨u', w', δ', hb'⟩ := hbands c hc' hs'
    exact hV hc' hb'
  have hd := hasDerivAt_of_eventually_incrementSum V hF heta hc hnonneg hlevel hb.optimal hevent
  exact ⟨u, w, δ, hb, hV hc hb, hd, by rw [hd.deriv, neg_neg]⟩

section ActualControl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

variable {eta cost : ℝ} {level : Fin (N + 1) → ℝ} {u w δ : Fin N → ℝ}

include hnull

/-- The real scalar extension agrees with the actual finite control value
whenever the proved adjacent-band certificate applies. -/
theorem realValue_eq_incrementSum
    (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    (initialLabel : Fin (N + 1)) :
    realValue S level eta 𝓕 initialLabel cost =
      SmallCostAdjacentLower.incrementSum F eta level cost :=
  realValue_eq_of_value_eq S level eta 𝓕 initialLabel hc.le
    (AdjacentControl.value_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
      heta hc hnonneg hlevel hb initialLabel)

/-- Near zero from the right, equality is a consequence of the actual
policy theorem, rather than a premise about the control value. -/
theorem eventually_realValue_eq_incrementSum
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (initialLabel : Fin (N + 1)) :
    realValue S level eta 𝓕 initialLabel
      =ᶠ[𝓝[>] (0 : ℝ)] SmallCostAdjacentLower.incrementSum F eta level := by
  filter_upwards [SmallCostAdjacentCriteria.eventually_bands hF heta hnonneg hlevel,
    self_mem_nhdsWithin] with cost hb hc
  obtain ⟨u, w, δ, hb⟩ := hb
  exact realValue_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
    heta hc hnonneg hlevel hb initialLabel

/-- The sharp four-thirds remainder for the actual supremum over all
admissible switching policies, from any prescribed initial label.
The constant term is the explicit frictionless envelope integral. -/
theorem value_remainder_isBigO
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (initialLabel : Fin (N + 1)) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun cost => realValue S level eta 𝓕 initialLabel cost -
        ((∫ y, MenuFrictionlessValue.envelope eta level y ∂GammaMeasure.law F) -
          MenuSmallCostAsymptotic.coefficient F eta level * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (4 / 3 : ℝ)) :=
  value_remainder_isBigO_of_eventually_incrementSum
    (realValue S level eta 𝓕 initialLabel) hF heta hnonneg hlevel
    (eventually_realValue_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
      heta hnonneg hlevel initialLabel)

/-- The leading two-thirds coefficient of the actual control-value
deficit, with no equality or asymptotic conclusion assumed as input. -/
theorem deficit_div_cost_pow_tendsto
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (initialLabel : Fin (N + 1)) :
    Tendsto (fun cost =>
      ((∫ y, MenuFrictionlessValue.envelope eta level y ∂GammaMeasure.law F) -
        realValue S level eta 𝓕 initialLabel cost) / cost ^ (2 / 3 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (MenuSmallCostAsymptotic.coefficient F eta level)) :=
  deficit_div_cost_pow_tendsto_of_eventually_incrementSum
    (realValue S level eta 𝓕 initialLabel) hF heta hnonneg hlevel
    (eventually_realValue_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
      heta hnonneg hlevel initialLabel)

/-- On a positive cost interval the actual control value is differentiable,
and its negative cost derivative is the sum of the two-over-duration terms
of the actual optimal pair bands. This follows from local exact equality,
independently of the asymptotic remainder. -/
theorem exists_cost_interval_with_derivative
    (heta : 0 < eta) (hnonneg : ∀ i, 0 ≤ level i) (hlevel : StrictMono level)
    (initialLabel : Fin (N + 1)) :
    ∃ cost₀ : ℝ, 0 < cost₀ ∧ ∀ cost, 0 < cost → cost < cost₀ →
      ∃ u w δ : Fin N → ℝ, SmallCostAdjacentCriteria.Bands F eta level cost u w δ ∧
        realValue S level eta 𝓕 initialLabel cost =
          SmallCostAdjacentLower.incrementSum F eta level cost ∧
        HasDerivAt (realValue S level eta 𝓕 initialLabel)
          (-(∑ r, 2 / CycleNumerator.duration F (u r) (w r))) cost ∧
        -deriv (realValue S level eta 𝓕 initialLabel) cost =
          ∑ r, 2 / CycleNumerator.duration F (u r) (w r) :=
  (small_cost_conclusions_of_bands (realValue S level eta 𝓕 initialLabel)
    hF heta hnonneg hlevel (fun {_} hc {_ _ _} hb =>
      realValue_eq_incrementSum hBF hBmeas hBcont hnull F x hF hx
        heta hc hnonneg hlevel hb initialLabel)).2

end ActualControl

end ItoPort.AdjacentControlAsymptotics
