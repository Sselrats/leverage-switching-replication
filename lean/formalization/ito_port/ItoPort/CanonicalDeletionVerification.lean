import ItoPort.PairStochasticCertificate
import ItoPort.ControlMenuMonotonicity
import ItoPort.ActualCIRControl

/-!
# Actual deletion from a concrete middle supersolution

This is the stochastic consumer for the canonical-deletion construction.
An analytic middle candidate supplies explicit finite-piecewise-C2 regularity,
generator bounds, and the two obstacle inequalities. The actual CIR finite
Itô identities, exceptional-state occupation, full-policy upper bound, and
outer-pair lower bound are derived here. No stochastic value or Itô conclusion
is an input. Constructing the least middle candidate remains a separate task.
-/

noncomputable section
namespace ItoPort.CanonicalDeletionVerification
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology ContDiff

/-- Concrete analytic regularity, with no stochastic fields. -/
structure MiddleRegularity (F : ℝ) (middle : ℝ → ℝ) where
  knots : Finset ℝ
  measurable : Measurable middle
  first : ContDiffOn ℝ 1 middle (Ioi 0)
  second : ContDiffOn ℝ 2 middle (Ioi 0 \ (knots : Set ℝ))
  slopeConstant : ℝ
  slope_nonneg : 0 ≤ slopeConstant
  slope_bound : ∀ y, 0 < y → |deriv middle y| ≤ slopeConstant
  generatorConstant : ℝ
  generator_nonneg : 0 ≤ generatorConstant
  generator_bound : ∀ y, 0 < y → y ∉ knots →
    |GeneratorIdentity.generator F middle y| ≤ generatorConstant * (1 + y)

def bias (F eta cost r j g a b : ℝ) (middle : ℝ → ℝ) : Fin 3 → ℝ → ℝ :=
  ![ActivePairBias.lowerBias F eta cost r j g a,
    middle, ActivePairBias.upperBias F eta r j g b]

variable {F eta cost r i j g a b : ℝ} {middle : ℝ → ℝ}

theorem bias_first (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : MiddleRegularity F middle) (k : Fin 3) :
    ContDiffOn ℝ 1 (bias F eta cost r j g a b middle k) (Ioi 0) := by
  fin_cases k
  · exact (ActivePairBias.lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost).contDiffOn
  · exact R.first
  · exact (ActivePairBias.upperBias_C1 hb.parameter hb.upper_pos hb.upper_root).contDiffOn

theorem bias_measurable (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : MiddleRegularity F middle) (k : Fin 3) :
    Measurable (bias F eta cost r j g a b middle k) := by
  fin_cases k
  · exact (ActivePairBias.lowerBias_C1 hb.parameter hb.lower_pos hb.lower_root cost).continuous.measurable
  · exact R.measurable
  · exact (ActivePairBias.upperBias_C1 hb.parameter hb.upper_pos hb.upper_root).continuous.measurable

theorem bias_regularity (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : MiddleRegularity F middle) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F eta cost r j g a b middle)) := by
  obtain ⟨Kp, hKp, hpbound⟩ := PairStochasticCertificate.uniform_bounds hb
  let Cp := AdjacentBiasGrowth.pairGeneratorGrowth eta r j g
  have hCp : 0 ≤ Cp := AdjacentBiasGrowth.pairGeneratorGrowth_nonneg eta r j g
  let K : Finset ℝ := PairStochasticCertificate.knots a b ∪ R.knots
  have hpair {y : ℝ} (hy : y ∉ K) : y ∉ PairStochasticCertificate.knots a b :=
    fun h => hy (Finset.mem_union_left _ h)
  have hmiddle {y : ℝ} (hy : y ∉ K) : y ∉ R.knots :=
    fun h => hy (Finset.mem_union_right _ h)
  refine ⟨{
    knots := fun _ => K
    first := bias_first hb R
    second := ?_
    slopeConstant := Kp + R.slopeConstant
    slope_nonneg := add_nonneg hKp R.slope_nonneg
    slope_bound := ?_
    generatorConstant := Cp + R.generatorConstant
    generator_nonneg := add_nonneg hCp R.generator_nonneg
    generator_bound := ?_
  }⟩
  · intro k y hy
    fin_cases k
    · exact (PairStochasticCertificate.bias_C2_away hb 0 (hpair hy.2)).contDiffWithinAt
    · exact (R.second.mono (fun _ hz => ⟨hz.1, hmiddle hz.2⟩)) y hy
    · exact (PairStochasticCertificate.bias_C2_away hb 1 (hpair hy.2)).contDiffWithinAt
  · intro k y hy
    fin_cases k
    · exact (hpbound 0 y hy.le).1.trans (le_add_of_nonneg_right R.slope_nonneg)
    · exact (R.slope_bound y hy).trans (le_add_of_nonneg_left hKp)
    · exact (hpbound 1 y hy.le).1.trans (le_add_of_nonneg_right R.slope_nonneg)
  · intro k y hy hk
    have hnonneg : 0 ≤ 1 + y := by linarith
    have hp := PairStochasticCertificate.generator_abs_le hb
    fin_cases k
    · apply (hp 0 hy (hpair hk)).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right R.generator_nonneg) hnonneg
    · exact (R.generator_bound y hy (hmiddle hk)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCp) hnonneg)
    · apply (hp 1 hy (hpair hk)).trans
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right R.generator_nonneg) hnonneg

/-- The lower and upper obstacles provide every middle/outer intervention
inequality; the pair band provides the remaining outer/outer inequalities. -/
theorem all_jump_le (hb : ActivePairHuber.Band F eta cost r j g a b)
    (hlower : ∀ y, 0 < y →
      max (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) - cost ≤ middle y)
    (hupper : ∀ y, 0 < y → middle y ≤
      min (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) + cost)
    (k l : Fin 3) {y : ℝ} (hy : 0 < y) :
    bias F eta cost r j g a b middle l y -
      bias F eta cost r j g a b middle k y ≤ cost := by
  have hl := hlower y hy
  have hu := hupper y hy
  have h01 := PairStochasticCertificate.all_jump_le hb 0 1 y
  have h10 := PairStochasticCertificate.all_jump_le hb 1 0 y
  have hl₀ := le_max_left (ActivePairBias.lowerBias F eta cost r j g a y)
    (ActivePairBias.upperBias F eta r j g b y)
  have hl₁ := le_max_right (ActivePairBias.lowerBias F eta cost r j g a y)
    (ActivePairBias.upperBias F eta r j g b y)
  have hu₀ := min_le_left (ActivePairBias.lowerBias F eta cost r j g a y)
    (ActivePairBias.upperBias F eta r j g b y)
  have hu₁ := min_le_right (ActivePairBias.lowerBias F eta cost r j g a y)
    (ActivePairBias.upperBias F eta r j g b y)
  dsimp [PairStochasticCertificate.bias] at h01 h10
  fin_cases k <;> fin_cases l <;> dsimp [bias] <;> linarith [hb.cost_pos]

theorem generator_reward_le (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : MiddleRegularity F middle)
    (hmiddle : ∀ y, 0 < y → y ∉ R.knots →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y ≤ g)
    (k : Fin 3) {y : ℝ} (hy : 0 < y)
    (hk : y ∉ PairStochasticCertificate.knots a b ∪ R.knots) :
    GeneratorIdentity.generator F (bias F eta cost r j g a b middle k) y +
      GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k) y ≤ g := by
  have hp : y ∉ PairStochasticCertificate.knots a b :=
    fun h => hk (Finset.mem_union_left _ h)
  have hm : y ∉ R.knots := fun h => hk (Finset.mem_union_right _ h)
  fin_cases k
  · exact PairStochasticCertificate.generator_reward_le hb 0 hy hp
  · exact hmiddle y hy hm
  · exact PairStochasticCertificate.generator_reward_le hb 1 hy hp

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
/-- Every admissible actual policy is bounded by the canonical outer gain
whenever the concrete middle candidate satisfies both switching obstacles. -/
theorem value_le_of_middle (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : MiddleRegularity F middle)
    (hmiddle : ∀ y, 0 < y → y ∉ R.knots →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y ≤ g)
    (hlower : ∀ y, 0 < y →
      max (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) - cost ≤ middle y)
    (hupper : ∀ y, 0 < y → middle y ≤
      min (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) + cost)
    (initial : Fin 3) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial ≤ (g : EReal) := by
  obtain ⟨Q⟩ := bias_regularity hb R
  apply StochasticVerificationLimit.value_le_of_bounded_slopes S
    (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0) eta cost hb.cost_pos
    (bias F eta cost r j g a b middle)
    (fun k => GeneratorIdentity.generator F (bias F eta cost r j g a b middle k))
    (bias_measurable hb R)
    (fun k y hy => ((bias_first hb R k).contDiffAt
      (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))
    (fun k => ⟨Q.slopeConstant, Q.slope_nonneg, Q.slope_bound k⟩)
  · exact fun p => CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx Q p
  · intro T
    have he := CIRSingletonOccupation.ae_avoid_countable hBF.toIsPreBrownianReal
      hBmeas hBcont F x hF hx T
      (PairStochasticCertificate.knots a b ∪ R.knots).finite_toSet.countable
    filter_upwards [he] with z hz k
    have hg := generator_reward_le hb R hmiddle k ((S).positive z.1 z.2) hz
    have hr : OccupationPremium.reward (ControlMenuMonotonicity.tripleLevels r i j)
        (fun _ => 0) id eta k ((S).process z.1 z.2) =
        GeneratorIdentity.reward eta (ControlMenuMonotonicity.tripleLevels r i j k)
          ((S).process z.1 z.2) := by
      unfold OccupationPremium.reward GeneratorIdentity.reward
      simp only [id_eq, sub_zero]
      ring
    simpa only [hr] using hg
  · exact fun k l y hy => all_jump_le hb hlower hupper k l hy

include hnull in
/-- Actual outer-pair inclusion and its proved band value close the
sufficient deletion direction from the explicit analytic middle candidate. -/
theorem value_eq_of_middle (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : MiddleRegularity F middle)
    (hmiddle : ∀ y, 0 < y → y ∉ R.knots →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y ≤ g)
    (hlower : ∀ y, 0 < y →
      max (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) - cost ≤ middle y)
    (hupper : ∀ y, 0 < y → middle y ≤
      min (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) + cost)
    (initial : Fin 3) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial = (g : EReal) := by
  apply le_antisymm
    (value_le_of_middle hBF hBmeas hBcont hnull F x hF hx hb R hmiddle hlower hupper initial)
  have hle := ControlMenuMonotonicity.outer_pair_value_le_triple S 𝓕 eta cost r i j
    hb.cost_pos.le (0 : Fin 2) initial
  rwa [PairControl.value_eq_of_band hBF hBmeas hBcont hnull F x hF hx hb] at hle

end Control

section AlmostEverywhereDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

/-- The same actual sufficient deletion result on a Brownian basis with only
a.e. continuous paths, using the established filtration-preserving repair. -/
theorem actual_value_eq_of_middle
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : MiddleRegularity F middle)
    (hmiddle : ∀ y, 0 < y → y ∉ R.knots →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y ≤ g)
    (hlower : ∀ y, 0 < y →
      max (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) - cost ≤ middle y)
    (hupper : ∀ y, 0 < y → middle y ≤
      min (ActivePairBias.lowerBias F eta cost r j g a y)
        (ActivePairBias.upperBias F eta r j g b y) + cost)
    (initial : Fin 3) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial = (g : EReal) :=
  value_eq_of_middle (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hb R hmiddle hlower hupper initial

end AlmostEverywhereDriver
end ItoPort.CanonicalDeletionVerification
