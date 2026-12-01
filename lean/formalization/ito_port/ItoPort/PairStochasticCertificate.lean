import ItoPort.CIRBiasRegularity
import ItoPort.CIRSwitchingIto
import Switching.ActivePairHuber
import Switching.PairBandValue

/-!
# Actual active-pair certificates at arbitrary positive costs

The two literal entrance/tail primitives are globally C1, genuinely C2
outside their two contacts, and have bounded first derivatives. Their actual
affine generator branches give a two-sided global growth bound, hence a
compact second-derivative bound. The actual root and area equations supply
the all-jump strip and verification inequality.

There is no small-cost restriction. The final upper bound is for all actual
admissible policies on the constructed CIR process. The finite-index Ito
identity and the exceptional-state occupation estimate are proved inputs
from the existing stochastic construction, not assumptions of the theorem.
-/

noncomputable section
namespace ItoPort.PairStochasticCertificate

open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- The actual two-label biases, with the lower-label fee shift included. -/
def bias (F eta cost i j g u w : ℝ) : Fin 2 → ℝ → ℝ :=
  ![ActivePairBias.lowerBias F eta cost i j g u,
    ActivePairBias.upperBias F eta i j g w]

/-- Only the actual two contacts are exceptional. -/
def knots (u w : ℝ) : Finset ℝ := {u, w}

theorem not_mem_knots {u w y : ℝ} (hy : y ∉ knots u w) : y ≠ u ∧ y ≠ w := by
  simpa only [knots, Finset.mem_insert, Finset.mem_singleton, not_or] using hy

variable {F eta cost i j g u w : ℝ}

theorem bias_C1 (hb : ActivePairHuber.Band F eta cost i j g u w) (k : Fin 2) :
    ContDiff ℝ 1 (bias F eta cost i j g u w k) := by
  fin_cases k
  · exact ActivePairBias.lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost
  · exact ActivePairBias.upperBias_C1 hb.parameter hb.upper_pos hb.upper_root

theorem bias_C2_away (hb : ActivePairHuber.Band F eta cost i j g u w)
    (k : Fin 2) {y : ℝ} (hy : y ∉ knots u w) :
    ContDiffAt ℝ 2 (bias F eta cost i j g u w k) y := by
  obtain ⟨hyu, hyw⟩ := not_mem_knots hy
  fin_cases k
  · exact contDiffAt_const.add
      (AdjacentBiasGrowth.primitive_C2_away hb.parameter hb.lower_pos hb.lower_root hyu)
  · exact AdjacentBiasGrowth.primitive_C2_away hb.parameter hb.upper_pos hb.upper_root hyw

theorem uniform_bounds (hb : ActivePairHuber.Band F eta cost i j g u w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : Fin 2, ∀ y : ℝ, 0 ≤ y →
      |deriv (bias F eta cost i j g u w k) y| ≤ K ∧
      |bias F eta cost i j g u w k y| ≤ K * (1 + y) := by
  obtain ⟨K₀, hK₀, h₀⟩ :=
    ActivePairBias.lowerBias_bounds hb.parameter hb.lower_pos hb.lower_root cost
  obtain ⟨K₁, hK₁, h₁⟩ :=
    ActivePairBias.upperBias_bounds hb.parameter hb.upper_pos hb.upper_root
  refine ⟨K₀ + K₁, add_nonneg hK₀ hK₁, fun k y hy => ?_⟩
  have hsum₀ : K₀ ≤ K₀ + K₁ := le_add_of_nonneg_right hK₁
  have hsum₁ : K₁ ≤ K₀ + K₁ := le_add_of_nonneg_left hK₀
  fin_cases k
  · exact ⟨(h₀ y hy).1.trans hsum₀,
      (h₀ y hy).2.trans (mul_le_mul_of_nonneg_right hsum₀ (by linarith))⟩
  · exact ⟨(h₁ y hy).1.trans hsum₁,
      (h₁ y hy).2.trans (mul_le_mul_of_nonneg_right hsum₁ (by linarith))⟩

/-- Both exact generator branches are bounded in absolute value. This does
not infer a two-sided bound from a one-sided verification inequality. -/
theorem generator_abs_le (hb : ActivePairHuber.Band F eta cost i j g u w)
    (k : Fin 2) {y : ℝ} (hy : 0 < y) (hk : y ∉ knots u w) :
    |GeneratorIdentity.generator F (bias F eta cost i j g u w k) y| ≤
      AdjacentBiasGrowth.pairGeneratorGrowth eta i j g * (1 + y) := by
  obtain ⟨hyu, hyw⟩ := not_mem_knots hk
  fin_cases k
  · change |GeneratorIdentity.generator F (ActivePairBias.lowerBias F eta cost i j g u) y| ≤ _
    rw [ActivePairBias.generator_lowerBias]
    exact AdjacentBiasGrowth.primitive_generator_abs_le hb.parameter hb.lower_pos hb.lower_root hy hyu
  · exact AdjacentBiasGrowth.primitive_generator_abs_le hb.parameter hb.upper_pos hb.upper_root hy hyw

theorem compact_second_bound (hb : ActivePairHuber.Band F eta cost i j g u w)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ L : ℝ≥0, ∀ k : Fin 2, ∀ y : ℝ, y ∈ Icc a b → y ∉ knots u w →
      |iteratedDeriv 2 (bias F eta cost i j g u w k) y| ≤ L := by
  obtain ⟨K, _, hK⟩ := uniform_bounds hb
  let C := AdjacentBiasGrowth.pairGeneratorGrowth eta i j g
  let L := ((C + K) * (1 + b)) / (a / F)
  refine ⟨⟨|L|, abs_nonneg L⟩, fun k y hy hk => ?_⟩
  have hy0 := ha.trans_le hy.1
  have hs := CIRBiasRegularity.second_deriv_abs_le (lt_trans zero_lt_one hb.parameter)
    ha hy (AdjacentBiasGrowth.pairGeneratorGrowth_nonneg eta i j g)
    (hK k y hy0.le).1 (generator_abs_le hb k hy0 hk)
  have hs' : |iteratedDeriv 2 (bias F eta cost i j g u w k) y| ≤ L := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hs
  exact hs'.trans (le_abs_self L)

/-- The actual area equation gives the full two-label intervention strip. -/
theorem all_jump_le (hb : ActivePairHuber.Band F eta cost i j g u w)
    (k l : Fin 2) (y : ℝ) :
    bias F eta cost i j g u w l y - bias F eta cost i j g u w k y ≤ cost := by
  have hs := ActivePairBias.difference_mem_strip hb.parameter hb.premium hb.labels hb.midpoint
    hb.lower_pos hb.lower_lt_peak hb.peak_lt_upper hb.lower_root hb.upper_root hb.bandArea_eq y
  unfold ActivePairBias.difference at hs
  fin_cases k <;> fin_cases l <;> dsimp [bias] <;> linarith [hb.cost_pos]

theorem generator_reward_le (hb : ActivePairHuber.Band F eta cost i j g u w)
    (k : Fin 2) {y : ℝ} (hy : 0 < y) (hk : y ∉ knots u w) :
    GeneratorIdentity.generator F (bias F eta cost i j g u w k) y +
      GeneratorIdentity.reward eta (PairBandValue.levels i j k) y ≤ g := by
  obtain ⟨hyu, hyw⟩ := not_mem_knots hk
  fin_cases k
  · exact ActivePairBias.generator_lowerBias_le hb.parameter hb.labels.le hb.midpoint
      hb.lower_pos hb.lower_lt_peak.le hb.lower_root hy hyu
  · exact ActivePairBias.generator_upperBias_le hb.parameter hb.labels.le hb.midpoint
      hb.upper_pos hb.peak_lt_upper.le hb.upper_root hy hyw

/-- All regularity fields for the actual finite-index CIR switching formula
are derived from the literal pair biases. -/
theorem bias_regularity (hb : ActivePairHuber.Band F eta cost i j g u w) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F eta cost i j g u w)) := by
  obtain ⟨K, hK, hbound⟩ := uniform_bounds hb
  exact ⟨{
    knots := fun _ => knots u w
    first := fun k => (bias_C1 hb k).contDiffOn
    second := fun k y hy => (bias_C2_away hb k hy.2).contDiffWithinAt
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun k y hy => (hbound k y hy.le).1
    generatorConstant := AdjacentBiasGrowth.pairGeneratorGrowth eta i j g
    generator_nonneg := AdjacentBiasGrowth.pairGeneratorGrowth_nonneg eta i j g
    generator_bound := fun k y hy hk => generator_abs_le hb k hy hk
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

theorem generator_reward_le_product_ae
    (hb : ActivePairHuber.Band F eta cost i j g u w) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ k : Fin 2,
      GeneratorIdentity.generator F (bias F eta cost i j g u w k) ((S).process z.1 z.2) +
        OccupationPremium.reward (PairBandValue.levels i j) (fun _ => 0) id eta k
          ((S).process z.1 z.2) ≤ g := by
  have he := CIRSingletonOccupation.ae_avoid_countable hBF.toIsPreBrownianReal
    hBmeas hBcont F x hF hx T (knots u w).finite_toSet.countable
  filter_upwards [he] with z hz k
  have h := generator_reward_le hb k ((S).positive z.1 z.2) hz
  have hr : OccupationPremium.reward (PairBandValue.levels i j) (fun _ => 0) id eta k
      ((S).process z.1 z.2) =
      GeneratorIdentity.reward eta (PairBandValue.levels i j k) ((S).process z.1 z.2) := by
    unfold OccupationPremium.reward GeneratorIdentity.reward
    simp only [id_eq, sub_zero]
    ring
  simpa only [hr] using h

include hnull in
/-- Upper bound for every actual admissible pair policy at any active cost.
The band supplies only actual analytic root/order/area conditions; no value,
noise-centering, expected-count, or verification-identity premise is required. -/
theorem value_le_band (hb : ActivePairHuber.Band F eta cost i j g u w)
    (initialLabel : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels i j) (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initialLabel ≤ (g : EReal) := by
  obtain ⟨R⟩ := bias_regularity hb
  obtain ⟨K, hK, hbound⟩ := uniform_bounds hb
  apply StochasticVerificationLimit.value_le_of_bounded_slopes S
    (PairBandValue.levels i j) (fun _ => 0) eta cost hb.cost_pos
    (bias F eta cost i j g u w)
    (fun k => GeneratorIdentity.generator F (bias F eta cost i j g u w k))
    (fun k => (bias_C1 hb k).continuous.measurable)
    (fun k y _ => (bias_C1 hb k).differentiable one_ne_zero y)
    (fun k => ⟨K, hK, fun y hy => (hbound k y hy.le).1⟩)
  · exact fun p => CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p
  · exact generator_reward_le_product_ae hBF hBmeas hBcont F x hF hx hb
  · exact fun k l y _ => all_jump_le hb k l y

end Control
end ItoPort.PairStochasticCertificate
