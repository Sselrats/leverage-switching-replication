import ItoPort.FrozenFourThresholdControl

/-!
# Actual switching rate of every fixed ordered four-threshold policy

The actual policy is unchanged when the charged cost changes from one to
two. Subtracting its proved deterministic-time expected payoff limits
therefore determines the expected count rate. No regenerative law, root
order, free-boundary equation or desired rate is an input.

Here `mixingRatio = J(zeta,beta) / J(gamma,zeta)`. The four unnormalized
atomic flow rates are `1, 1 + mixingRatio, mixingRatio, 1`; consequently their
sum is `3 + 2 * mixingRatio`, not `1 + 2 * mixingRatio` with this definition.
-/

noncomputable section
namespace ItoPort.FrozenFourThresholdRate
open Switching MeasureTheory ProbabilityTheory Filter Set
open Switching.FourThresholdOccupation
open scoped NNReal ENNReal Topology BigOperators

/-- Literal cost affinity of the actual balanced-measure objective. -/
theorem gain_one_sub_two {F : ℝ} {N : ℕ} (p : BalancedPremium.Policy F N)
    (level fee : Fin (N + 1) → ℝ) (eta : ℝ) :
    BalancedPremium.gain level fee 1 p eta - BalancedPremium.gain level fee 2 p eta =
      BalancedPremium.switchRate p := by
  unfold BalancedPremium.gain OccupationGap.objective BalancedPremium.switchRate
  ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {gamma a zeta beta : ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "P" => FrozenFourThresholdControl.actualPolicy hBF hBmeas hBcont hnull F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels

/-- The expected count per unit deterministic time converges to the actual
switching mass of the explicit normalized occupation vector. -/
theorem expectedCount_tendsto (ho : Ordered gamma a zeta beta) :
    Tendsto (fun t : ℝ => ControlCountRate.expectedCount (P ho) t.toNNReal / t) atTop
      (𝓝 (BalancedPremium.switchRate (FourThresholdOccupation.policy hF ho))) := by
  obtain ⟨hN, hone, _⟩ := FrozenFourThresholdControl.policy_gain
    hBF hBmeas hBcont hnull F x hF hx ho 0 1 (by norm_num)
  have htwo := (FrozenFourThresholdControl.policy_gain
    hBF hBmeas hBcont hnull F x hF hx ho 0 2 (by norm_num)).2.1
  have honeR := ControlCountRate.payoff_average_tendsto S (P ho)
    levels (fun _ => 0) 0 1 (by norm_num) hN hone
  have htwoR := ControlCountRate.payoff_average_tendsto S (P ho)
    levels (fun _ => 0) 0 2 (by norm_num) hN htwo
  have hh := honeR.sub htwoR
  rw [gain_one_sub_two] at hh
  apply hh.congr
  intro t
  rw [ControlCountRate.payoff_cost_affine S (P ho) levels (fun _ => 0) 0 1 2
    t.toNNReal (hN _)]
  ring

/-- The explicit coefficient follows from the four actual flow masses. -/
theorem expectedCount_tendsto_explicit (ho : Ordered gamma a zeta beta) :
    Tendsto (fun t : ℝ => ControlCountRate.expectedCount (P ho) t.toNNReal / t) atTop
      (𝓝 ((3 + 2 * mixingRatio F gamma zeta beta) / duration F a beta)) := by
  have he : BalancedPremium.switchRate (FourThresholdOccupation.policy hF ho) =
      (3 + 2 * mixingRatio F gamma zeta beta) / duration F a beta :=
    FourThresholdOccupation.switching_mass hF ho
  simpa only [he] using expectedCount_tendsto hBF hBmeas hBcont hnull F x hF hx ho

/-- Arbitrary initial-label correction has the same actual expected count
rate. Both cost limits are proved for this same initialized policy. -/
theorem initialized_expectedCount_tendsto_explicit (ho : Ordered gamma a zeta beta)
    (initial : Fin 3) :
    Tendsto (fun t : ℝ => ControlCountRate.expectedCount
      (PolicyInitializationGain.transfer (P ho) initial) t.toNNReal / t) atTop
      (𝓝 ((3 + 2 * mixingRatio F gamma zeta beta) / duration F a beta)) := by
  let q := PolicyInitializationGain.transfer (P ho) initial
  obtain ⟨hN, hone, _⟩ := FrozenFourThresholdControl.initialized_policy_gain
    hBF hBmeas hBcont hnull F x hF hx ho 0 1 (by norm_num) initial
  have htwo := (FrozenFourThresholdControl.initialized_policy_gain
    hBF hBmeas hBcont hnull F x hF hx ho 0 2 (by norm_num) initial).2.1
  have honeR := ControlCountRate.payoff_average_tendsto S q
    levels (fun _ => 0) 0 1 (by norm_num) hN hone
  have htwoR := ControlCountRate.payoff_average_tendsto S q
    levels (fun _ => 0) 0 2 (by norm_num) hN htwo
  have hh := honeR.sub htwoR
  rw [gain_one_sub_two] at hh
  have he : BalancedPremium.switchRate (FourThresholdOccupation.policy hF ho) =
      (3 + 2 * mixingRatio F gamma zeta beta) / duration F a beta :=
    FourThresholdOccupation.switching_mass hF ho
  rw [he] at hh
  apply hh.congr
  intro t
  rw [ControlCountRate.payoff_cost_affine S q levels (fun _ => 0) 0 1 2
    t.toNNReal (hN _)]
  ring

end ItoPort.FrozenFourThresholdRate
