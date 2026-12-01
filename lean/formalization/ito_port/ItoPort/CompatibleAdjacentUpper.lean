import ItoPort.CompatibleAdjacentControl
import ItoPort.PolicyJumpVerification
import ItoPort.PolicyJumpRelation

/-!
# Verification for the actual adjacent-policy class

The neighboring bias inequalities need nonnegative endpoint values and
the two neighboring area bounds. They do not require the inequalities for
direct switching between the two outer modes. The restricted objective
retains all actual adjacent policies, including infinite expected counts.
-/

noncomputable section
namespace ItoPort.CompatibleAdjacentUpper
open Switching CompatibleAreas CompatibleBias CompatibleBiasRegularity CompatibleBiasStrip
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators

variable {F eta cost g k gamma a u zeta b beta : ℝ}

/-- The actual lower-neighbor difference has a nonnegative range under
only the necessary endpoint sign, with no outer-switch upper bound. -/
theorem d1_range_reduced (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta) (x : ℝ) :
    0 ≤ d1 F eta g k gamma a beta x ∧
      d1 F eta g k gamma a beta x ≤ area12 F eta g k u beta := by
  have hh := range_of_unimodal_constant_tails (h.gamma_lt_a.trans h.a_lt_u).le h.u_lt_beta.le
    (d1_monotone_left h) (d1_antitone_right h)
    (fun y hy => d1_left_constant h hy) (fun y hy => d1_right_constant h hy)
    (by simpa only [d1_gamma h] using hQ) (by simp only [d1_beta, le_refl]) x
  simpa only [d1_at_u h] using hh

theorem d3_range_reduced (h : RootOrder F eta g k gamma a u zeta b beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta) (x : ℝ) :
    0 ≤ d3 F eta g k gamma a b beta x ∧
      d3 F eta g k gamma a b beta x ≤ area23 F eta k gamma zeta := by
  have hh := range_of_unimodal_constant_tails h.gamma_lt_zeta.le (h.zeta_lt_b.trans h.b_lt_beta).le
    (d3_monotone_left h) (d3_antitone_right h)
    (fun y hy => d3_left_constant h hy) (fun y hy => d3_right_constant h hy)
    (by simp only [d3_gamma h, le_refl]) (by simpa only [d3_beta h] using hH) x
  simpa only [d3_at_zeta h] using hh

/-- Exactly the neighboring directed pairs are bounded by one switching
cost; no inequality for a direct outer-to-outer jump is used. -/
theorem adjacent_abs_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta ≤ 2 * cost)
    (l m : Fin 3) (hstep : m.val = l.val + 1 ∨ l.val = m.val + 1) (x : ℝ) :
    |bias F eta cost g k gamma a b beta m x - bias F eta cost g k gamma a b beta l x| ≤ cost := by
  have hlow : |(middle F eta g k gamma a beta x - cost) - lower F eta g k gamma a beta x| ≤ cost := by
    have hh := d1_range_reduced h hQ x
    unfold d1 at hh
    apply abs_le.mpr
    constructor <;> linarith
  have hhigh : |(middle F eta g k gamma a beta x - cost) - upper F eta g b x| ≤ cost := by
    have hh := d3_range_reduced h hH x
    unfold d3 at hh
    apply abs_le.mpr
    constructor <;> linarith
  fin_cases l <;> fin_cases m <;> norm_num at hstep <;> first
    | omega
    | simpa [bias, abs_sub_comm] using hlow
    | simpa [bias, abs_sub_comm] using hhigh

theorem adjacent_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta ≤ 2 * cost)
    (l m : Fin 3) (hstep : m.val = l.val + 1 ∨ l.val = m.val + 1) (x : ℝ) :
    bias F eta cost g k gamma a b beta m x - bias F eta cost g k gamma a b beta l x ≤ cost :=
  (le_abs_self _).trans (adjacent_abs_le h hQ hH h12 h23 l m hstep x)

section Class
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {initial : Fin 3}

/-- Every charged finite successor intervention changes the index by one.
Time-zero and simultaneous interventions are included in this condition. -/
def Adjacent (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) : Prop :=
  ∀ᵐ outcome ∂μ, ∀ n : ℕ, p.times (n + 1) outcome < ⊤ →
    (p.labels (n + 1) outcome).val = (p.labels n outcome).val + 1 ∨
      (p.labels n outcome).val = (p.labels (n + 1) outcome).val + 1

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}

/-- Actual supremum over the adjacent subclass, with the same extended
finite-horizon expectations and liminf gain as the full policy objective. -/
def value (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (eta cost : ℝ) (hcost : 0 ≤ cost) (𝓕 : Filtration ℝ≥0 mΩ) (initial : Fin 3) : EReal :=
  ⨆ p : {p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial // Adjacent p},
    CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hcost p.val

theorem gain_le_value (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (eta cost : ℝ) (hcost : 0 ≤ cost)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (hp : Adjacent p) :
    CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hcost p ≤
      value S eta cost hcost 𝓕 initial :=
  le_iSup (fun q : {p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial // Adjacent p} =>
    CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hcost q.val) ⟨p, hp⟩

theorem value_le_full (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (eta cost : ℝ) (hcost : 0 ≤ cost) :
    value S eta cost hcost 𝓕 initial ≤
      CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hcost 𝓕 initial :=
  iSup_le fun p => CIRSwitchingControl.gain_le_value S CompatibleMeasureCertificate.levels
    (fun _ => 0) eta cost hcost p.val
end Class

section Control
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "U" => bias F eta cost g k gamma a b beta

include hnull

/-- The actual neighboring jump restriction suffices for the stochastic
upper bound, including policies with infinite expected counts. -/
theorem gain_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta ≤ 2 * cost) (hc : 0 < cost)
    {initial : Fin 3} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (hp : Adjacent p) :
    CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le p ≤ (g : EReal) := by
  obtain ⟨R⟩ := CompatibleStochasticCertificate.bias_regularity h cost
  apply PolicyJumpVerification.gain_le_of_bounded_slopes (S)
    CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc p U
    (fun l => GeneratorIdentity.generator F (U l))
    (fun l => (bias_C1 h cost l).continuous.measurable)
    (fun l y _ => (bias_C1 h cost l).differentiable one_ne_zero y)
    (fun l => ⟨R.slopeConstant, R.slope_nonneg, R.slope_bound l⟩)
  · exact CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p
  · exact CompatibleStochasticCertificate.generator_reward_le_product_ae hBF hBmeas hBcont F x hF hx h cost
  · exact PolicyJumpRelation.truncated_jump_le p.times p.labels (S).process U
      (fun l m : Fin 3 => m.val = l.val + 1 ∨ l.val = m.val + 1) (S).positive hp
      (fun l m y hstep _ => adjacent_le h hQ hH h12 h23 l m hstep y)

/-- Supremum over precisely the actual adjacent subclass. -/
theorem value_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta ≤ 2 * cost) (hc : 0 < cost) (initial : Fin 3) :
    value (S) eta cost hc.le 𝓕 initial ≤ (g : EReal) :=
  iSup_le fun p => gain_le hBF hBmeas hBcont hnull F x hF hx h hQ hH h12 h23 hc p.val p.property

/-- Neighboring area calibration supplies an actual attaining policy, so
the restricted value equals g under the reduced sign conditions. -/
theorem value_eq (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta)
    (hc : 0 < cost) (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    value (S) eta cost hc.le 𝓕 initial = (g : EReal) := by
  apply le_antisymm (value_le hBF hBmeas hBcont hnull F x hF hx h hQ hH h12.le h23.le hc initial)
  let p := CompatibleAdjacentControl.initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial
  have hp : Adjacent p := CompatibleAdjacentControl.initialized_policy_adjacent hBF hBmeas hBcont hnull F x hF hx h initial
  have hg := (CompatibleAdjacentControl.initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx h hc h12 h23 initial).2.2
  rw [← hg]
  exact gain_le_value (S) eta cost hc.le p hp

/-- The same policy attains the restricted supremum, has integrable counts
at every finite horizon, and has the genuine expected-average limit. -/
theorem value_eq_and_attainment (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta)
    (hc : 0 < cost) (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    value (S) eta cost hc.le 𝓕 initial = (g : EReal) ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial, Adjacent p ∧
        (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
        Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain (S) CompatibleMeasureCertificate.levels
          (fun _ => 0) eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
        CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le p = (g : EReal) := by
  refine ⟨value_eq hBF hBmeas hBcont hnull F x hF hx h hQ hH hc h12 h23 initial,
    CompatibleAdjacentControl.initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial,
    CompatibleAdjacentControl.initialized_policy_adjacent hBF hBmeas hBcont hnull F x hF hx h initial, ?_⟩
  exact CompatibleAdjacentControl.initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx h hc h12 h23 initial
end Control

/-- The same restricted-class optimum on the manuscript's supplied
a.e.-continuous Brownian basis; the filtration and policy class are retained. -/
theorem value_eq_and_attainment_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta)
    (hH : 0 ≤ area13 F eta g a b - coupling F eta g k gamma a beta)
    (hc : 0 < cost) (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    let S := ActualCIRControl.solution hBF hcont hnull F x h.parameter hx
    value S eta cost hc.le 𝓕 initial = (g : EReal) ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial, Adjacent p ∧
        (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
        Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S CompatibleMeasureCertificate.levels
          (fun _ => 0) eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
        CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le p = (g : EReal) :=
  value_eq_and_attainment (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x h.parameter hx h hQ hH hc h12 h23 initial

end ItoPort.CompatibleAdjacentUpper
