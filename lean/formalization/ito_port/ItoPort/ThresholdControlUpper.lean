import ItoPort.ThresholdStochasticCertificate
import ItoPort.StochasticVerificationLimit
import ItoPort.CIRSwitchingIto

/-!
# The actual finite-menu threshold gives an upper bound on the full control value

The deterministic certificate is evaluated on the canonical constructed CIR.
Its finite exceptional set is avoided for ordinary time-times-probability
almost every point. The actual filtered CIR bias formula supplies the finite
switching identity. No occupation identity, Itô decomposition, expected-count
bound, or verification conclusion is an input to the value bound below.
-/

noncomputable section

namespace ItoPort.ThresholdControlUpper

open Switching Set Filter MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- The control objective's fee-free reward is the literal reward used in
the scalar generator certificate. -/
theorem reward_eq {N : ℕ} (level : ℕ → ℝ) (eta : ℝ)
    (i : Fin (N + 1)) (y : ℝ) :
    OccupationPremium.reward (fun i : Fin (N + 1) => level i) (fun _ => 0) id eta i y =
      GeneratorIdentity.reward eta (level i) y := by
  unfold OccupationPremium.reward GeneratorIdentity.reward
  simp only [id_eq]
  ring

/-- In a nontrivial ordered menu, even the one-edge path gives a strictly
positive threshold, so a cost above the threshold is automatically positive. -/
theorem threshold_pos {N : ℕ} {F eta : ℝ} {level : ℕ → ℝ}
    (hN : 1 ≤ N) (hF : 1 < F) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) :
    0 < FiniteMenuThreshold.gammaThreshold F eta level N := by
  have hc : 0 < FiniteMenuThreshold.costs F eta level 0 1 :=
    PairCost.cost_pos (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF))
      hF heta (horder 0 1 (by omega) hN) hpremium
  have hp : PathCertificate.CostPath (FiniteMenuThreshold.costs F eta level)
      1 1 (FiniteMenuThreshold.costs F eta level 0 1) := by
    simpa using PathCertificate.CostPath.step (by omega : 0 < 1)
      (PathCertificate.CostPath.zero (c := FiniteMenuThreshold.costs F eta level))
  have hh := FiniteMenuThreshold.score_le_threshold hN hp
  norm_num at hh
  exact hc.trans_le hh

section ConstructedProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "A" => CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx

/-- All labels satisfy the literal generator inequality on one product-a.e.
event. This is an ordinary product-measure statement, not a statewise a.e.
claim applied to an arbitrary selector. -/
theorem generator_reward_le_product_ae
    {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ} (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i : Fin (N + 1),
      GeneratorIdentity.generator F (MenuOccupationCertificate.certificate F eta cost level i)
          ((A).process z.1 z.2) +
        OccupationPremium.reward (fun i : Fin (N + 1) => level i) (fun _ => 0) id eta i
          ((A).process z.1 z.2) ≤ PairCost.meanReward eta (level 0) := by
  filter_upwards [ThresholdStochasticCertificate.constructed_generator_properties_ae
    hB hBmeas hBcont F x hF hx (cost := cost) heta horder hpremium T] with z hz i
  rw [reward_eq]
  exact (hz i).2

end ConstructedProcess

section Control

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "A" =>
  CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

include hnull in
/-- Above the actual finite-path threshold, every admissible indexed policy
has long-run gain at most the anchor mean reward. The full policy supremum
includes policies with infinite expected count. The only stochastic premises
are a supplied filtered Brownian motion, its continuous paths, and measurable
null sets in the filtration at zero. -/
theorem value_le
    {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ}
    (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hc : 0 < cost)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value (A) (fun i : Fin (N + 1) => level i)
      (fun _ => 0) eta cost hc.le 𝓕 initialLabel ≤
        (PairCost.meanReward eta (level 0) : EReal) := by
  let u : Fin (N + 1) → ℝ → ℝ :=
    fun i => MenuOccupationCertificate.certificate F eta cost level i
  obtain ⟨D, K, C, hK, hC, hfirst, hbound, hsecond, _, hstrip, hgen⟩ :=
    ThresholdStochasticCertificate.certificate_properties hF heta horder hpremium hcost
  let R : CIRSwitchingIto.Regularity F u := {
    knots := fun _ => D
    first := fun i => (hfirst i).contDiffOn
    second := fun i y hy => (hsecond i y hy.1 hy.2).contDiffWithinAt
    slopeConstant := K
    slope_nonneg := hK
    slope_bound := fun i y hy => (hbound i y hy.le).1
    generatorConstant := C
    generator_nonneg := hC
    generator_bound := fun i y hy hd => (hgen i y hy hd).1
  }
  apply StochasticVerificationLimit.value_le_of_bounded_slopes
    (A) (fun i : Fin (N + 1) => level i) (fun _ => 0) eta cost hc
    u (fun i => GeneratorIdentity.generator F (u i))
    (fun i => (hfirst i).continuous.measurable)
    (fun i y _ => (hfirst i).differentiable (by norm_num) y)
    (fun i => ⟨K, hK, fun y hy => (hbound i y hy.le).1⟩)
  · intro p
    exact CIRSwitchingIto.actualFiniteIdentity hBF hBmeas hBcont hnull F x hF hx R p
  · intro T
    exact generator_reward_le_product_ae hBF.toIsPreBrownianReal hBmeas hBcont
      F x hF hx heta horder hpremium T
  · intro i j y hy
    exact (le_abs_self _).trans (hstrip i j y hy.le)

include hnull in
/-- For a nontrivial menu, positive intervention cost follows from the
threshold condition itself. -/
theorem value_le_of_threshold
    {N : ℕ} {eta cost : ℝ} {level : ℕ → ℝ}
    (hN : 1 ≤ N) (heta : 0 < eta)
    (horder : ∀ a b, a < b → b ≤ N → level a < level b)
    (hpremium : eta < (level 0 + level 1) / 2)
    (hcost : FiniteMenuThreshold.gammaThreshold F eta level N ≤ cost)
    (initialLabel : Fin (N + 1)) :
    CIRSwitchingControl.value (A) (fun i : Fin (N + 1) => level i)
      (fun _ => 0) eta cost ((threshold_pos hN hF heta horder hpremium).trans_le hcost).le
      𝓕 initialLabel ≤ (PairCost.meanReward eta (level 0) : EReal) :=
  value_le hBF hBmeas hBcont hnull F x hF hx heta horder hpremium
    ((threshold_pos hN hF heta horder hpremium).trans_le hcost) hcost initialLabel

end Control

end ItoPort.ThresholdControlUpper
