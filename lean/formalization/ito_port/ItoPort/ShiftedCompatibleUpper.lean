import ItoPort.TransverseContactControl

/-!
# A common shift of the compatible lower and middle biases

When the outer band has area `2 cost` and its coupling lies between `cost`
and `2 cost`, the usual unshifted four bounds need not hold. Adding
`coupling - cost` to both the lower and middle modes leaves every generator
unchanged. Their mutual strip is controlled by `area12`, and the remaining
middle/upper strip by `area23 + coupling - cost`.

The literal shifted functions are constructed here, with their regularity,
all-jump inequalities, and full actual CIR control upper bound. The outer
pair supplies attainment and equality. No stochastic formula, expected
count, desired value bound, or four-threshold optimality is assumed.
-/

noncomputable section
namespace ItoPort.ShiftedCompatibleUpper

open Switching CompatibleAreas CompatibleBiasStrip
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralCLM
open scoped Topology NNReal ENNReal ContDiff

variable {F eta cost g k gamma a u zeta b beta : ℝ}

/-- The two lower modes receive the same deterministic shift. -/
def shift (F eta cost g k gamma a beta : ℝ) : Fin 3 → ℝ :=
  ![coupling F eta g k gamma a beta - cost,
    coupling F eta g k gamma a beta - cost, 0]

def bias (F eta cost g k gamma a b beta : ℝ) (i : Fin 3) (y : ℝ) : ℝ :=
  CompatibleBias.bias F eta cost g k gamma a b beta i y +
    shift F eta cost g k gamma a beta i

/-- Only nonnegative endpoint values are needed for the first unimodal range. -/
theorem d1_range_of_coupling_nonneg
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : 0 ≤ coupling F eta g k gamma a beta) (y : ℝ) :
    0 ≤ d1 F eta g k gamma a beta y ∧
      d1 F eta g k gamma a beta y ≤ area12 F eta g k u beta := by
  have hh := range_of_unimodal_constant_tails (h.gamma_lt_a.trans h.a_lt_u).le h.u_lt_beta.le
    (d1_monotone_left h) (d1_antitone_right h)
    (fun x hx => d1_left_constant h hx) (fun x hx => d1_right_constant h hx)
    (by simpa only [d1_gamma h] using hQ) (by simp only [d1_beta, le_refl]) y
  simpa only [d1_at_u h] using hh

/-- The second unimodal range requires only the other nonnegative endpoint. -/
theorem d3_range_of_outer_nonneg
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta ≤ area13 F eta g a b) (y : ℝ) :
    0 ≤ d3 F eta g k gamma a b beta y ∧
      d3 F eta g k gamma a b beta y ≤ area23 F eta k gamma zeta := by
  have hh := range_of_unimodal_constant_tails h.gamma_lt_zeta.le
    (h.zeta_lt_b.trans h.b_lt_beta).le (d3_monotone_left h) (d3_antitone_right h)
    (fun x hx => d3_left_constant h hx) (fun x hx => d3_right_constant h hx)
    (by simp only [d3_gamma h, le_refl]) (by simpa only [d3_beta h] using sub_nonneg.mpr hQ) y
  simpa only [d3_at_zeta h] using hh

theorem all_switching_abs_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hc : 0 ≤ cost) (h13 : area13 F eta g a b = 2 * cost)
    (hQlo : cost ≤ coupling F eta g k gamma a beta)
    (hQhi : coupling F eta g k gamma a beta ≤ 2 * cost)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta + coupling F eta g k gamma a beta - cost ≤ 2 * cost)
    (i j : Fin 3) (y : ℝ) :
    |bias F eta cost g k gamma a b beta j y -
      bias F eta cost g k gamma a b beta i y| ≤ cost := by
  have hd1 := d1_range_of_coupling_nonneg h (hc.trans hQlo) y
  have hd3 := d3_range_of_outer_nonneg h (h13 ▸ hQhi) y
  have ho := outerDifference_range h y
  unfold d1 at hd1
  unfold d3 at hd3
  unfold outerDifference at ho
  have h01 : |bias F eta cost g k gamma a b beta 1 y -
      bias F eta cost g k gamma a b beta 0 y| ≤ cost := by
    change |(CompatibleBias.middle F eta g k gamma a beta y - cost +
      (coupling F eta g k gamma a beta - cost)) -
      (CompatibleBias.lower F eta g k gamma a beta y +
      (coupling F eta g k gamma a beta - cost))| ≤ cost
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h12' : |bias F eta cost g k gamma a b beta 2 y -
      bias F eta cost g k gamma a b beta 1 y| ≤ cost := by
    change |(CompatibleBias.upper F eta g b y + 0) -
      (CompatibleBias.middle F eta g k gamma a beta y - cost +
      (coupling F eta g k gamma a beta - cost))| ≤ cost
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h02 : |bias F eta cost g k gamma a b beta 2 y -
      bias F eta cost g k gamma a b beta 0 y| ≤ cost := by
    change |(CompatibleBias.upper F eta g b y + 0) -
      (CompatibleBias.lower F eta g k gamma a beta y +
      (coupling F eta g k gamma a beta - cost))| ≤ cost
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  fin_cases i <;> fin_cases j
  · simpa only [sub_self, abs_zero] using hc
  · exact h01
  · exact h02
  · rw [abs_sub_comm]
    exact h01
  · simpa only [sub_self, abs_zero] using hc
  · exact h12'
  · rw [abs_sub_comm]
    exact h02
  · rw [abs_sub_comm]
    exact h12'
  · simpa only [sub_self, abs_zero] using hc

theorem bias_C1 (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) : ContDiff ℝ 1 (bias F eta cost g k gamma a b beta i) :=
  (CompatibleBiasRegularity.bias_C1 h cost i).add contDiff_const

theorem generator_eq (i : Fin 3) (y : ℝ) :
    GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) y =
      GeneratorIdentity.generator F (CompatibleBias.bias F eta cost g k gamma a b beta i) y :=
  GeneratorIntegrability.generator_add_const _ _ _ _

theorem bias_regularity (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F eta cost g k gamma a b beta)) := by
  obtain ⟨R⟩ := CompatibleStochasticCertificate.bias_regularity h cost
  exact ⟨{
    knots := R.knots
    first := fun i => (R.first i).add contDiffOn_const
    second := fun i => (R.second i).add contDiffOn_const
    slopeConstant := R.slopeConstant
    slope_nonneg := R.slope_nonneg
    slope_bound := fun i y hy => by
      change |deriv (fun z => CompatibleBias.bias F eta cost g k gamma a b beta i z +
        shift F eta cost g k gamma a beta i) y| ≤ R.slopeConstant
      rw [deriv_add_const']
      exact R.slope_bound i y hy
    generatorConstant := R.generatorConstant
    generator_nonneg := R.generator_nonneg
    generator_bound := fun i y hy hk => by
      rw [generator_eq]
      exact R.generator_bound i y hy hk
  }⟩

section Control
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

include hnull in
/-- The shifted certificate bounds every original admissible policy. -/
theorem value_le (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (h13 : area13 F eta g a b = 2 * cost)
    (hQlo : cost ≤ coupling F eta g k gamma a beta)
    (hQhi : coupling F eta g k gamma a beta ≤ 2 * cost)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta + coupling F eta g k gamma a beta - cost ≤ 2 * cost)
    (initial : Fin 3) :
    CIRSwitchingControl.value S CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le 𝓕 initial ≤ (g : EReal) := by
  obtain ⟨R⟩ := bias_regularity h cost
  apply StochasticVerificationLimit.value_le_of_bounded_slopes
    S CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc
    (bias F eta cost g k gamma a b beta)
    (fun i => GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i))
    (fun i => (bias_C1 h cost i).continuous.measurable)
    (fun i y _ => (bias_C1 h cost i).differentiable one_ne_zero y)
    (fun i => ⟨R.slopeConstant, R.slope_nonneg, R.slope_bound i⟩)
  · intro p
    exact CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p
  · intro T
    simpa only [generator_eq] using
      CompatibleStochasticCertificate.generator_reward_le_product_ae hBF hBmeas hBcont F x hF hx h cost T
  · intro i j y _
    exact (le_abs_self _).trans (all_switching_abs_le h hc.le h13 hQlo hQhi h12 h23 i j y)

include hnull in
/-- Actual outer-only attainment, full value equality, and zero deletion loss. -/
theorem outer_region (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (h13 : area13 F eta g a b = 2 * cost)
    (hQlo : cost ≤ coupling F eta g k gamma a beta)
    (hQhi : coupling F eta g k gamma a beta ≤ 2 * cost)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta + coupling F eta g k gamma a beta - cost ≤ 2 * cost) :
    TransverseContactControl.OuterRegion S 𝓕 eta cost g hc := by
  refine ⟨?_, ?_, ?_⟩
  · intro initial
    obtain ⟨p, _, _, hp, _⟩ := ContactCoattainment.exists_outer_policy
      hBF hBmeas hBcont hnull F x hF hx h hc h13 initial
    apply le_antisymm (value_le hBF hBmeas hBcont hnull F x hF hx h hc h13 hQlo hQhi h12 h23 initial)
    rw [← hp]
    exact CIRSwitchingControl.gain_le_value S CompatibleMeasureCertificate.levels
      (fun _ => 0) eta cost hc.le p
  · exact fun initial => PairControl.value_eq_of_band hBF hBmeas hBcont hnull F x hF hx
      (ContactCoattainment.outerBand h hc h13) initial
  · intro initial
    obtain ⟨p, hN, hlim, hp, hout⟩ := ContactCoattainment.exists_outer_policy
      hBF hBmeas hBcont hnull F x hF hx h hc h13 initial
    exact ⟨p, ⟨hN, hlim, hp⟩, hout⟩

end Control

/-- The same complete conclusion for a merely a.e. continuous Brownian driver. -/
theorem outer_region_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x)
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (h13 : area13 F eta g a b = 2 * cost)
    (hQlo : cost ≤ coupling F eta g k gamma a beta)
    (hQhi : coupling F eta g k gamma a beta ≤ 2 * cost)
    (h12 : area12 F eta g k u beta ≤ 2 * cost)
    (h23 : area23 F eta k gamma zeta + coupling F eta g k gamma a beta - cost ≤ 2 * cost) :
    TransverseContactControl.OuterRegion
      (ActualCIRControl.solution hBF hcont hnull F x h.parameter hx) 𝓕 eta cost g hc :=
  outer_region (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x h.parameter hx h hc h13 hQlo hQhi h12 h23

end ItoPort.ShiftedCompatibleUpper
end
