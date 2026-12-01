import ItoPort.StochasticCertificateRegularity
import ItoPort.CIRSingletonOccupation

/-!
# The actual finite-menu threshold certificate on CIR paths

The two genuine affine generator branches give a two-sided linear-growth
bound. This estimate is independent of the one-sided verification inequality.
The actual recursive-potential certificate is then packaged with its finite
exceptional set, C1/C2 regularity, bounded slope, and all-jump strip.

The constructed CIR process avoids the finite exception set for ordinary
time-times-probability almost every point. This transfers the generator
inequality without assuming a stationary marginal or a transition density.
No switching policy, expected-objective bound, or verification theorem is
asserted here.
-/

noncomputable section
namespace ItoPort.ThresholdStochasticCertificate
open Switching Set Filter MeasureTheory ProbabilityTheory
open StochasticCertificateRegularity
open scoped BigOperators Topology ContDiff NNReal

variable {N : ℕ} {F eta cost : ℝ} {level : ℕ → ℝ}

/-- Additive path potentials leave the actual differential operator unchanged. -/
theorem generator_eq_value (i : ℕ) (x : ℝ) :
    GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i) x =
      GeneratorIdentity.generator F (GeneratorIdentity.value F eta (level 0) (level i)) x :=
  GeneratorIntegrability.generator_add_const _ _ _ _

/-- These are actual branch identities, including the identical anchor label.
The exceptional set removes precisely the possible nonanchor clipping points. -/
theorem generator_eq_branches (hF : 1 < F) {x : ℝ} (hx : 0 < x)
    (hne : x ∉ thresholdExceptions F eta level N) (i : Fin (N + 1)) :
    GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i) x =
      if 0 < BiasOscillation.edge F eta (level 0) (level i) x
      then PairCost.meanReward eta (level 0) - GeneratorIdentity.reward eta (level i) x
      else -((level 0) ^ 2 / 2) * (1 - x) := by
  rw [generator_eq_value]
  by_cases hi : level 0 = level i
  · rw [← hi]
    simp only [BiasOscillation.edge_self, lt_self_iff_false]
    exact GeneratorIntegrability.generator_value_self_formula hF eta (level 0) x
  · have hz := edge_ne_zero_of_outside hne i hi
    split_ifs with hp
    · linarith [GeneratorIdentity.generator_value_eq_of_pos hF hx hp]
    · exact GeneratorIntegrability.generator_value_eq_of_neg hF
        (lt_of_le_of_ne (le_of_not_gt hp) hz)

/-- Explicit, nonnegative growth constant for each label. -/
def labelGeneratorBound (eta anchor label : ℝ) : ℝ :=
  |PairCost.meanReward eta anchor| + |eta * label| + label ^ 2 / 2 + anchor ^ 2 / 2

theorem labelGeneratorBound_nonneg (eta anchor label : ℝ) :
    0 ≤ labelGeneratorBound eta anchor label := by
  unfold labelGeneratorBound
  positivity

private theorem active_branch_abs_le {x : ℝ} (hx : 0 ≤ x) (eta anchor label : ℝ) :
    |PairCost.meanReward eta anchor - GeneratorIdentity.reward eta label x| ≤
      labelGeneratorBound eta anchor label * (1 + x) := by
  have hs : 0 ≤ label ^ 2 / 2 := by positivity
  have ha : 0 ≤ anchor ^ 2 / 2 := by positivity
  calc
    _ = |(PairCost.meanReward eta anchor - eta * label) + (label ^ 2 / 2) * x| := by
      congr 1
      unfold GeneratorIdentity.reward
      ring
    _ ≤ |PairCost.meanReward eta anchor - eta * label| + |(label ^ 2 / 2) * x| :=
      abs_add_le _ _
    _ ≤ (|PairCost.meanReward eta anchor| + |eta * label|) + (label ^ 2 / 2) * x := by
      rw [abs_of_nonneg (mul_nonneg hs hx)]
      exact add_le_add (abs_sub (PairCost.meanReward eta anchor) (eta * label)) le_rfl
    _ ≤ labelGeneratorBound eta anchor label * (1 + x) := by
      unfold labelGeneratorBound
      nlinarith [abs_nonneg (PairCost.meanReward eta anchor), abs_nonneg (eta * label),
        mul_nonneg (abs_nonneg (PairCost.meanReward eta anchor)) hx,
        mul_nonneg (abs_nonneg (eta * label)) hx, mul_nonneg ha hx]

private theorem clipped_branch_abs_le {x : ℝ} (hx : 0 ≤ x) (eta anchor label : ℝ) :
    |-(anchor ^ 2 / 2) * (1 - x)| ≤ labelGeneratorBound eta anchor label * (1 + x) := by
  have ha : 0 ≤ anchor ^ 2 / 2 := by positivity
  have hlin : |1 - x| ≤ 1 + x := by
    simpa only [abs_one, abs_of_nonneg hx] using abs_sub (1 : ℝ) x
  rw [abs_mul, abs_neg, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left hlin ha).trans
    (mul_le_mul_of_nonneg_right (by
      unfold labelGeneratorBound
      nlinarith [abs_nonneg (PairCost.meanReward eta anchor), abs_nonneg (eta * label),
        sq_nonneg label]) (by linarith))

/-- The two-sided bound is deduced from the two actual branch formulas. -/
theorem generator_abs_le_label (hF : 1 < F) {x : ℝ} (hx : 0 < x)
    (hne : x ∉ thresholdExceptions F eta level N) (i : Fin (N + 1)) :
    |GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i) x| ≤
      labelGeneratorBound eta (level 0) (level i) * (1 + x) := by
  rw [generator_eq_branches hF hx hne i]
  split_ifs
  · exact active_branch_abs_le hx.le eta (level 0) (level i)
  · exact clipped_branch_abs_le hx.le eta (level 0) (level i)

def generatorBound (eta : ℝ) (level : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i : Fin (N + 1), labelGeneratorBound eta (level 0) (level i)

theorem generatorBound_nonneg (eta : ℝ) (level : ℕ → ℝ) (N : ℕ) :
    0 ≤ generatorBound eta level N :=
  Finset.sum_nonneg fun _ _ => labelGeneratorBound_nonneg _ _ _

/-- A single constant controls every label for all positive states off the
actual finite contact set. -/
theorem generator_abs_le (hF : 1 < F) {x : ℝ} (hx : 0 < x)
    (hne : x ∉ thresholdExceptions F eta level N) (i : Fin (N + 1)) :
    |GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i) x| ≤
      generatorBound eta level N * (1 + x) :=
  (generator_abs_le_label hF hx hne i).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun (j : Fin (N + 1)) _ =>
      labelGeneratorBound_nonneg eta (level 0) (level j))
      (Finset.mem_univ i)) (by linarith))

theorem generator_le_anchor (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) {x : ℝ} (hx : 0 < x)
    (hne : x ∉ thresholdExceptions F eta level N) (i : Fin (N + 1)) :
    GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i) x +
      GeneratorIdentity.reward eta (level i) x ≤ PairCost.meanReward eta (level 0) := by
  rw [generator_eq_value]
  obtain ⟨hab, hm⟩ := MenuOccupationCertificate.anchor_conditions horder hpremium i
  by_cases hi : level 0 = level i
  · rw [← hi]
    exact (GeneratorIdentity.generator_value_self hF eta (level 0) x).le
  · exact GeneratorIdentity.generator_value_le_of_edge_ne_zero hF heta hx
      (lt_of_le_of_ne hab hi) (hm.resolve_left hi) (edge_ne_zero_of_outside hne i hi)

/-- Positive-domain bounded slopes and linear growth, including at contacts
and the entrance endpoint. The potential shifts are included in the bound. -/
theorem uniform_bounds (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (cost : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : Fin (N + 1)) x, 0 ≤ x →
      |deriv (MenuOccupationCertificate.certificate F eta cost level i) x| ≤ K ∧
      |MenuOccupationCertificate.certificate F eta cost level i x| ≤ K * (1 + x) := by
  classical
  let shift (i : Fin (N + 1)) :=
    2 * PathCertificate.potential (FiniteMenuThreshold.costs F eta level) (cost / 2) i
  let K (i : Fin (N + 1)) := BiasRegularity.slopeBound eta (level 0) (level i) + |shift i|
  have hK (i : Fin (N + 1)) : 0 ≤ K i := add_nonneg
    (BiasRegularity.slopeBound_nonneg heta.le
      (MenuOccupationCertificate.anchor_conditions horder hpremium i).1) (abs_nonneg _)
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), fun i x hx => ?_⟩
  obtain ⟨hab, hm⟩ := MenuOccupationCertificate.anchor_conditions horder hpremium i
  have hm' : level 0 = level i ∨ eta ≤ (level 0 + level i) / 2 :=
    hm.imp_right le_of_lt
  have hKi : K i ≤ ∑ j, K j :=
    Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)
  constructor
  · change |deriv (fun y => GeneratorIdentity.value F eta (level 0) (level i) y + shift i) x| ≤ _
    rw [deriv_add_const']
    exact (BiasRegularity.value_deriv_abs_le hF heta.le hab hm' hx).trans
      ((le_add_of_nonneg_right (abs_nonneg (shift i))).trans hKi)
  · have hg := BiasRegularity.shifted_value_linear_growth hF heta.le hab hm' hx (shift i)
    calc
      _ ≤ BiasRegularity.slopeBound eta (level 0) (level i) * x + |shift i| := hg
      _ ≤ K i * (1 + x) := by
        dsimp [K]
        nlinarith [BiasRegularity.slopeBound_nonneg heta.le hab,
          mul_nonneg (abs_nonneg (shift i)) hx]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKi (by linarith)

/-- All deterministic requirements for the actual threshold upper certificate,
with the same finite contact set in every assertion. -/
theorem certificate_properties (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost) :
    ∃ S : Finset ℝ, ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      (∀ i : Fin (N + 1), ContDiff ℝ 1 (MenuOccupationCertificate.certificate F eta cost level i)) ∧
      (∀ (i : Fin (N + 1)) x, 0 ≤ x →
        |deriv (MenuOccupationCertificate.certificate F eta cost level i) x| ≤ K ∧
        |MenuOccupationCertificate.certificate F eta cost level i x| ≤ K * (1 + x)) ∧
      (∀ (i : Fin (N + 1)) x, 0 < x → x ∉ S →
        ContDiffAt ℝ 2 (MenuOccupationCertificate.certificate F eta cost level i) x) ∧
      (∀ a : ℝ, 0 < a → ∀ b : ℝ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ (i : Fin (N + 1)) x, x ∈ Icc a b → x ∉ S →
          |deriv (deriv (MenuOccupationCertificate.certificate F eta cost level i)) x| ≤ D) ∧
      (∀ (i j : Fin (N + 1)) x, 0 ≤ x →
        |MenuOccupationCertificate.certificate F eta cost level j x -
          MenuOccupationCertificate.certificate F eta cost level i x| ≤ cost) ∧
      (∀ (i : Fin (N + 1)) x, 0 < x → x ∉ S →
        |GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i) x| ≤
          C * (1 + x) ∧
        GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i) x +
          GeneratorIdentity.reward eta (level i) x ≤ PairCost.meanReward eta (level 0)) := by
  classical
  let hs := thresholdExceptions_finite hF heta horder hpremium
  obtain ⟨K, hK, hbound⟩ := uniform_bounds hF heta horder hpremium cost
  refine ⟨hs.toFinset, K, generatorBound eta level N, hK,
    generatorBound_nonneg eta level N, fun i => threshold_C1 hF eta cost level i,
    hbound, ?_, ?_, ?_, ?_⟩
  · intro i x hx hne
    exact threshold_C2At hF hx (by simpa only [Set.Finite.mem_toFinset] using hne) cost i
  · intro a ha b
    obtain ⟨D, hD, hd⟩ := threshold_second_bound (N := N) (eta := eta) (level := level) hF ha cost b
    exact ⟨D, hD, fun i x hx hne => hd i x hx (by simpa only [Set.Finite.mem_toFinset] using hne)⟩
  · intro i j x hx
    exact MenuOccupationCertificate.certificate_difference_abs_le hF heta horder hpremium hcost
      (by have := i.isLt; omega) (by have := j.isLt; omega) hx
  · intro i x hx hne
    have hn : x ∉ thresholdExceptions F eta level N := by
      simpa only [Set.Finite.mem_toFinset] using hne
    exact ⟨generator_abs_le hF hx hn i, generator_le_anchor hF heta horder hpremium hx hn i⟩

section ConstructedProcess
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (F x₀ : ℝ) (hF : 1 < F) (hx₀ : 0 < x₀)

local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x₀ hF hx₀

/-- The actual constructed CIR path obeys both generator bounds on a single
ordinary product-a.e. event for all finite labels. No Gamma marginal is used. -/
theorem constructed_generator_properties_ae
    {eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ} (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i : Fin (N + 1),
      |GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i)
          (X z.1 z.2)| ≤ generatorBound eta level N * (1 + X z.1 z.2) ∧
      GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i)
          (X z.1 z.2) + GeneratorIdentity.reward eta (level i) (X z.1 z.2) ≤
        PairCost.meanReward eta (level 0) := by
  have havoid := CIRSingletonOccupation.ae_avoid_countable hB hBmeas hBcont F x₀ hF hx₀ T
    (thresholdExceptions_finite hF heta horder hpremium).countable
  filter_upwards [havoid] with z hz i
  have hx := CIRUnclippedPath.process_positive hB hBmeas hBcont F x₀ hF hx₀ z.1 z.2
  exact ⟨generator_abs_le hF hx hz i, generator_le_anchor hF heta horder hpremium hx hz i⟩

/-- Any state-dependent choice of a label inherits the pointwise inequality.
No admissibility or measurability claim about that selector is made here. -/
theorem constructed_selected_generator_le_ae
    {eta cost : ℝ} {level : ℕ → ℝ} {N : ℕ} (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (T : ℝ≥0)
    (selector : ℝ≥0 × Ω → Fin (N + 1)) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      GeneratorIdentity.generator F
          (MenuOccupationCertificate.certificate F eta cost level (selector z)) (X z.1 z.2) +
        GeneratorIdentity.reward eta (level (selector z)) (X z.1 z.2) ≤
      PairCost.meanReward eta (level 0) :=
  (constructed_generator_properties_ae hB hBmeas hBcont F x₀ hF hx₀
    (cost := cost) heta horder hpremium T).mono fun z hz => (hz (selector z)).2

end ConstructedProcess
end ItoPort.ThresholdStochasticCertificate
