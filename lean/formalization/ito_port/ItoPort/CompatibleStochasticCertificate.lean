import Switching.CompatibleMeasureCertificate
import ItoPort.AdjacentBiasGrowth
import ItoPort.CIRSwitchingIto
import ItoPort.ActualCIRControl

/-!
# The compatible certificate bounds every actual CIR switching policy

The actual compatible biases are globally C1, C2 away from their four
contacts, and have bounded slopes. Their exact affine generator branches
provide a two-sided linear-growth bound. Actual CIR singleton occupation
then transfers the generator inequality to a common product-a.e. event.

The existing finite-index CIR Itô theorem discharges all stochastic formula
and integrability obligations in the full-policy verification theorem.
Neither a value inequality, a finite expected switch count, a stationary
marginal, nor an Itô formula is assumed. These are actual stochastic upper
bounds corresponding to v6.4.3 Lemma M6.1; construction and attainment of a
four-threshold stochastic policy remain separate from this module.
-/

noncomputable section
namespace ItoPort.CompatibleStochasticCertificate

open Switching CompatibleAreas CompatibleBias CompatibleBiasRegularity
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators ContDiff

/-- All possible positive-state contacts of the three literal biases. -/
def knots (gamma a b beta : ℝ) : Finset ℝ := {gamma, a, b, beta}

theorem not_mem_knots {gamma a b beta y : ℝ} (hy : y ∉ knots gamma a b beta) :
    y ≠ gamma ∧ y ≠ a ∧ y ≠ b ∧ y ≠ beta := by
  simpa only [knots, Finset.mem_insert, Finset.mem_singleton, not_or] using hy

variable {F eta cost g k gamma a u zeta b beta : ℝ}

/-- The middle bias is genuinely C2 on each open branch, with no claim
of a second derivative at either joining point. -/
theorem middle_C2_away (h : RootOrder F eta g k gamma a u zeta b beta)
    {y : ℝ} (hyγ : y ≠ gamma) (hyβ : y ≠ beta) :
    ContDiffAt ℝ 2 (middle F eta g k gamma a beta) y := by
  have hd := (middle_C1 h).differentiable one_ne_zero
  rcases lt_or_gt_of_ne hyγ with hleft | hright
  · have hc : ContDiffOn ℝ 2 (middle F eta g k gamma a beta) (Iio gamma) := by
      rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
      refine ⟨hd.differentiableOn, by simp, ?_⟩
      apply (ActivePairBias.entranceSlope_contDiff_one h.parameter eta 3 g).contDiffOn.congr
      intro x hx
      exact middle_deriv_of_le_gamma h hx.le
    exact hc.contDiffAt (Iio_mem_nhds hleft)
  · rcases lt_or_gt_of_ne hyβ with hmid | htail
    · have hc : ContDiffOn ℝ 2 (middle F eta g k gamma a beta) (Ioo gamma beta) := by
        rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨hd.differentiableOn, by simp, ?_⟩
        apply ((middleSlope_contDiffOn h.parameter eta g k).mono
          (show Ioo gamma beta ⊆ Ioi (0 : ℝ) from fun x hx => h.gamma_pos.trans hx.1)).congr
        intro x hx
        exact middle_deriv_of_between h hx.1 hx.2.le
      exact hc.contDiffAt (Ioo_mem_nhds hright hmid)
    · have hc : ContDiffOn ℝ 2 (middle F eta g k gamma a beta) (Ioi beta) := by
        rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨hd.differentiableOn, by simp, ?_⟩
        apply ((ActivePairBias.tailSlope_contDiffOn_one h.parameter eta 1 g).mono
          (show Ioi beta ⊆ Ioi (0 : ℝ) from fun x hx => h.beta_pos.trans hx)).congr
        intro x hx
        exact middle_deriv_of_gt_beta h hx
      exact hc.contDiffAt (Ioi_mem_nhds htail)

/-- A shared finite contact set suffices for all three actual bias functions. -/
theorem bias_C2_away (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) {y : ℝ} (hy : y ∉ knots gamma a b beta) :
    ContDiffAt ℝ 2 (bias F eta cost g k gamma a b beta i) y := by
  obtain ⟨hyγ, hya, hyb, hyβ⟩ := not_mem_knots hy
  fin_cases i
  · exact contDiffAt_const.add
      (AdjacentBiasGrowth.primitive_C2_away h.parameter h.a_pos h.a_root hya)
  · exact (middle_C2_away h hyγ hyβ).sub contDiffAt_const
  · exact AdjacentBiasGrowth.primitive_C2_away h.parameter h.b_pos h.b_root hyb

/-- A single bound controls the slopes and growth of all three modes. -/
theorem uniform_bounds (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fin 3, ∀ y : ℝ, 0 ≤ y →
      |deriv (bias F eta cost g k gamma a b beta i) y| ≤ K ∧
      |bias F eta cost g k gamma a b beta i y| ≤ K * (1 + y) := by
  choose K hK hb using bias_bounds h cost
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun i y hy => ?_⟩
  have hKi : K i ≤ ∑ j, K j := Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  exact ⟨(hb i y hy).1.trans hKi,
    (hb i y hy).2.trans (mul_le_mul_of_nonneg_right hKi (by linarith))⟩

/-- Each literal generator is exactly `g - R_j` on each open branch.
This is stronger than the one-sided verification inequality and supplies
an independent absolute-growth estimate. -/
theorem generator_eq_branch (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) {y : ℝ} (hy : 0 < y) (hk : y ∉ knots gamma a b beta) :
    ∃ j : Fin 3, GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) y =
      g - GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels j) y := by
  obtain ⟨hyγ, hya, hyb, hyβ⟩ := not_mem_knots hk
  fin_cases i
  · change ∃ j : Fin 3, GeneratorIdentity.generator F
      (ActivePairBias.lowerBias F eta (coupling F eta g k gamma a beta) 1 3 g a) y = _
    rw [ActivePairBias.generator_lowerBias]
    rcases lt_or_gt_of_ne hya with hleft | hright
    · exact ⟨2, ActivePairBias.generator_primitive_of_lt h.parameter h.a_pos h.a_root hy hleft⟩
    · exact ⟨0, ActivePairBias.generator_primitive_of_gt h.parameter h.a_pos h.a_root hright⟩
  · change ∃ j : Fin 3, GeneratorIdentity.generator F
      (fun x => middle F eta g k gamma a beta x - cost) y = _
    rw [middle_shift_generator]
    rcases lt_or_gt_of_ne hyγ with hleft | hright
    · exact ⟨2, generator_middle_of_lt_gamma h hy hleft⟩
    · rcases lt_or_gt_of_ne hyβ with hmid | htail
      · exact ⟨1, generator_middle_of_between h hright hmid⟩
      · exact ⟨0, generator_middle_of_gt_beta h htail⟩
  · change ∃ j : Fin 3, GeneratorIdentity.generator F
      (ActivePairBias.primitive F eta 1 3 g b) y = _
    rcases lt_or_gt_of_ne hyb with hleft | hright
    · exact ⟨2, ActivePairBias.generator_primitive_of_lt h.parameter h.b_pos h.b_root hy hleft⟩
    · exact ⟨0, ActivePairBias.generator_primitive_of_gt h.parameter h.b_pos h.b_root hright⟩

def generatorBound (eta g : ℝ) : ℝ :=
  |g| + ∑ i : Fin 3, AdjacentBiasGrowth.rewardGrowth eta (CompatibleMeasureCertificate.levels i)

theorem generatorBound_nonneg (eta g : ℝ) : 0 ≤ generatorBound eta g :=
  add_nonneg (abs_nonneg g) (Finset.sum_nonneg fun _i _ => AdjacentBiasGrowth.rewardGrowth_nonneg _ _)

/-- Two-sided linear growth follows from the actual affine branches. -/
theorem generator_abs_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) {y : ℝ} (hy : 0 < y) (hk : y ∉ knots gamma a b beta) :
    |GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) y| ≤
      generatorBound eta g * (1 + y) := by
  obtain ⟨j, hj⟩ := generator_eq_branch h cost i hy hk
  rw [hj]
  apply (AdjacentBiasGrowth.gain_sub_reward_abs_le eta
    (CompatibleMeasureCertificate.levels j) g hy.le).trans
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  change |g| + _ ≤ |g| + _
  exact add_le_add le_rfl
    (Finset.single_le_sum (fun i _ => AdjacentBiasGrowth.rewardGrowth_nonneg eta
      (CompatibleMeasureCertificate.levels i)) (Finset.mem_univ j))

/-- The manuscript's generator inequalities hold pointwise off four contacts. -/
theorem generator_reward_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) {y : ℝ} (hy : 0 < y) (hk : y ∉ knots gamma a b beta) :
    GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) y +
      GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) y ≤ g := by
  obtain ⟨hyγ, hya, hyb, hyβ⟩ := not_mem_knots hk
  have hp := CompatibleBiasStrip.outer_peaks h
  fin_cases i
  · exact ActivePairBias.generator_lowerBias_le h.parameter (by norm_num) (by norm_num)
      h.a_pos hp.1.le h.a_root hy hya
  · change GeneratorIdentity.generator F (fun x => middle F eta g k gamma a beta x - cost) y +
      GeneratorIdentity.reward eta 2 y ≤ g
    rw [middle_shift_generator]
    exact generator_middle_le h hy hyγ hyβ
  · exact ActivePairBias.generator_upperBias_le h.parameter (by norm_num) (by norm_num)
      h.b_pos hp.2.le h.b_root hy hyb

/-- All analytic fields of the actual CIR switching formula are derived
from the real compatible biases, with no Itô or moment conclusion as input. -/
theorem bias_regularity (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) :
    Nonempty (CIRSwitchingIto.Regularity F (bias F eta cost g k gamma a b beta)) := by
  obtain ⟨K, hK, hbound⟩ := uniform_bounds h cost
  exact ⟨{
    knots := fun _ => knots gamma a b beta
    first := fun i => (bias_C1 h cost i).contDiffOn
    second := fun i y hy => (bias_C2_away h cost i hy.2).contDiffWithinAt
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun i y hy => (hbound i y hy.le).1
    generatorConstant := generatorBound eta g
    generator_nonneg := generatorBound_nonneg eta g
    generator_bound := fun i y hy hk => generator_abs_le h cost i hy hk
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

/-- The actual CIR spends zero ordinary product time at the four contacts;
thus every mode satisfies the generator inequality on one common event. -/
theorem generator_reward_le_product_ae
    (h : RootOrder F eta g k gamma a u zeta b beta) (cost : ℝ) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i : Fin 3,
      GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) ((S).process z.1 z.2) +
        OccupationPremium.reward CompatibleMeasureCertificate.levels (fun _ => 0) id eta i
          ((S).process z.1 z.2) ≤ g := by
  have he := CIRSingletonOccupation.ae_avoid_countable hBF.toIsPreBrownianReal
    hBmeas hBcont F x hF hx T (knots gamma a b beta).finite_toSet.countable
  filter_upwards [he] with z hz i
  have hg := generator_reward_le h cost i ((S).positive z.1 z.2) hz
  convert hg using 1
  unfold OccupationPremium.reward GeneratorIdentity.reward
  simp only [id_eq]
  ring

include hnull in
/-- The compatible certificate bounds the full actual control value,
including policies with infinite finite-horizon expected switch count.
Only the analytic root order/four bounds and positive intervention cost
are added to the actual filtered Brownian construction hypotheses. -/
theorem value_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (initialLabel : Fin 3) :
    CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le 𝓕 initialLabel ≤ (g : EReal) := by
  obtain ⟨R⟩ := bias_regularity h cost
  apply StochasticVerificationLimit.value_le_of_bounded_slopes
    (S) CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc
    (bias F eta cost g k gamma a b beta)
    (fun i => GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i))
    (fun i => (bias_C1 h cost i).continuous.measurable)
    (fun i y _ => (bias_C1 h cost i).differentiable one_ne_zero y)
    (fun i => ⟨R.slopeConstant, R.slope_nonneg, R.slope_bound i⟩)
  · intro p
    exact CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p
  · exact generator_reward_le_product_ae hBF hBmeas hBcont F x hF hx h cost
  · intro i j y _
    exact (le_abs_self _).trans (CompatibleBiasStrip.all_switching_abs_le h hf i j y)

include hnull in
/-- Every actual admissible policy obeys the same upper bound individually. -/
theorem gain_le (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    {initialLabel : Fin 3} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le p ≤ (g : EReal) :=
  (CIRSwitchingControl.gain_le_value (S) CompatibleMeasureCertificate.levels
    (fun _ => 0) eta cost hc.le p).trans
      (value_le hBF hBmeas hBcont hnull F x hF hx h hf hc initialLabel)

end Control

/-- The same actual upper bound on the manuscript's a.e.-continuous Brownian
basis. The existing driver repair preserves the supplied filtration and uses
one null event for every time. No state law or stochastic representation is
added as a hypothesis. -/
theorem value_le_ae_driver
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (x : ℝ) (hx : 0 < x)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (initialLabel : Fin 3) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x h.parameter hx)
      CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc.le 𝓕 initialLabel ≤
        (g : EReal) :=
  value_le (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x h.parameter hx h hf hc initialLabel

end ItoPort.CompatibleStochasticCertificate
