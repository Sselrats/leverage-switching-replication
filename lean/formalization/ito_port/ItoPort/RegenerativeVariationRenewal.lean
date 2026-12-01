import ItoPort.RegenerativeVariationBound

/-! # Renewal assembly from cumulative reward and variation

This generic adapter consumes actual marked-cycle identities, genuine iid
laws and moments, and deterministic cumulative-variation estimates. It
derives the unfinished-cycle model internally. Concrete producers must
prove these inputs from their original stopping policies; no stochastic
limit is an input here.
-/

noncomputable section
namespace ItoPort.RegenerativeVariationRenewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ]
  {X : ℕ → Ω → IIDDelayedRenewalReward.Mark}
  {R : ℕ → Ω → ℝ≥0} {A V : ℝ≥0 → Ω → ℝ}

/-- Genuine whole-mark integrability and actual cumulative identities are
sufficient for the full expected renewal-reward theorem. Initial and
cycle nonnegativity and the unfinished-cycle estimate are proved here. -/
theorem expected_reward_tendsto
    (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X (n + 1)) (X 1) μ μ)
    (hI0 : Integrable (X 0) μ) (hI1 : Integrable (X 1) μ)
    (hmean : 0 < ∫ ω, (X 1 ω).1 ∂μ)
    (hA : ∀ T : ℝ≥0, AEStronglyMeasurable (A T) μ)
    (hentry : ∀ᵐ ω ∂μ, (X 0 ω).1 = (R 0 ω : ℝ) ∧ (X 0 ω).2.2 = V (R 0 ω) ω)
    (hcycle : ∀ᵐ ω ∂μ, ∀ n,
      (X (n + 1) ω).1 = (R (n + 1) ω : ℝ) - R n ω ∧
      (X (n + 1) ω).2.1 = A (R (n + 1) ω) ω - A (R n ω) ω ∧
      (X (n + 1) ω).2.2 = V (R (n + 1) ω) ω - V (R n ω) ω)
    (hRmono : ∀ᵐ ω ∂μ, Monotone (fun n => R n ω))
    (hVmono : ∀ᵐ ω ∂μ, Monotone (fun t => V t ω))
    (hbound : ∀ᵐ ω ∂μ, (∀ t, |A t ω| ≤ V t ω) ∧
      ∀ s t, s ≤ t → |A t ω - A s ω| ≤ V t ω - V s ω)
    (hunbounded : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < R n ω) :
    (∀ T : ℝ≥0, Integrable (A T) μ) ∧
      Tendsto (fun T : ℝ => (∫ ω, A T.toNNReal ω ∂μ) / T) atTop
        (𝓝 ((∫ ω, (X 1 ω).2.1 ∂μ) / (∫ ω, (X 1 ω).1 ∂μ))) := by
  have hDn : ∀ᵐ ω ∂μ, 0 ≤ IIDDelayedRenewalReward.entry X ω := by
    filter_upwards [hentry] with ω he
    change 0 ≤ (X 0 ω).1
    rw [he.1]
    exact (R 0 ω).coe_nonneg
  have hLn : ∀ᵐ ω ∂μ, 0 ≤ IIDDelayedRenewalReward.length X 0 ω := by
    filter_upwards [hcycle, hRmono] with ω hc hm
    change 0 ≤ (X 1 ω).1
    rw [(hc 0).1]
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hm (Nat.zero_le 1)))
  have hYV : ∀ᵐ ω ∂μ, |IIDDelayedRenewalReward.reward X 0 ω| ≤
      IIDDelayedRenewalReward.variation X 0 ω := by
    filter_upwards [hcycle, hRmono, hbound] with ω hc hm hb
    change |(X 1 ω).2.1| ≤ (X 1 ω).2.2
    rw [(hc 0).2.1, (hc 0).2.2]
    exact hb.2 (R 0 ω) (R 1 ω) (hm (Nat.zero_le 1))
  have hp := RegenerativeVariationBound.partialRewardBound
    hA hentry hcycle hVmono hbound hunbounded
  have hl := IIDDelayedRenewalReward.expected_reward_tendsto hX hind hid
    hI0.fst hDn hI0.snd.snd hI1.fst hLn hmean hI1.snd.snd hYV hp
  refine ⟨fun T => ?_, hl.2⟩
  simpa only [Real.toNNReal_coe] using hl.1 (T : ℝ) T.coe_nonneg

end ItoPort.RegenerativeVariationRenewal
