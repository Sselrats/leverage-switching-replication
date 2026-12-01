import ItoPort.CalibratedSwitchingLimit
import ItoPort.SwitchingTelescoping
import ItoPort.CIRSwitchingControl
import ItoPort.CIRConstructedMean
import Switching.FiniteHorizonVerification

/-!
# Passing an actual finite-index verification identity to the full policy

The finite-index expected identity is an explicit intermediate input, together
with genuine integrability of its generator and jump sum. The inequalities
below are derived from the actual generator-plus-reward and actual jump bounds.
Terminal, reward, and count expectations then pass to the full indexed policy.

This module does not supply the modewise stochastic identity. In particular,
the filtered Brownian and adaptation hypotheses needed to derive that identity
must be checked by its stochastic caller; they are not implicit consequences
of the definition of `CIRSwitchingControl.Policy`.
-/

noncomputable section

namespace ItoPort.StochasticVerificationLimit

open MeasureTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open CalibratedSwitchingLimit
open scoped NNReal ENNReal Topology BigOperators

variable {Ω Label : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
/-- Summation over the actual positive switch indices, including time-zero
and simultaneous interventions. -/
theorem truncatedJumpSum_le
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → ℝ) (u : Label → ℝ → ℝ)
    (m : ℕ) (T : ℝ≥0) (ω : Ω) {cost : ℝ}
    (hjump : ∀ n ∈ SwitchingCount.truncatedEvents τ m T ω,
      SwitchingTelescoping.switchJump τ ι X u n ω ≤ cost) :
    SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω ≤
      cost * (SwitchingCount.truncatedCount τ m T ω : ℝ) := by
  unfold SwitchingTelescoping.truncatedJumpSum SwitchingCount.truncatedCount
  calc
    _ ≤ ∑ _n ∈ SwitchingCount.truncatedEvents τ m T ω, cost :=
      Finset.sum_le_sum hjump
    _ = _ := by simp [mul_comm]

section FiniteHorizon

variable [IsProbabilityMeasure μ]
  [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  (τ : ℕ → Ω → WithTop ℝ≥0)
  (hpath : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => τ (n + 1) ω) ∧
    SwitchingCount.NoAccumulation τ ω)
  (ι : ℕ → Ω → Label)
  (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n))
  (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (Function.uncurry X))
  (hXpos : ∀ t ω, 0 < X t ω) (T : ℝ≥0)

include hpath hτ hι hX hXpos

/-- Actual finite-index verification, with no assumed payoff bound.
Jump integrability is separate because an upper jump bound alone does not
control its negative part. -/
theorem truncated_expected_payoff_le
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (u L R : Label → ℝ → ℝ) (hR : ∀ i, Measurable (R i))
    {C cost g : ℝ}
    (hRBound : ∀ i y, 0 < y → |R i y| ≤ C * (1 + |y|))
    (m : ℕ)
    (hLI : Integrable (fun z : ℝ≥0 × Ω =>
      L (SwitchingLabel.truncatedProcess τ ι m z.1 z.2) (X z.1 z.2))
      ((timeMeasure_T T).prod μ))
    (hJI : Integrable (SwitchingTelescoping.truncatedJumpSum τ ι X u m T) μ)
    (hid :
      (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) -
        (∫ ω, u (ι 0 ω) (X 0 ω) ∂μ) =
      (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) +
        (∫ ω, SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω ∂μ))
    (hgenerator : ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (X z.1 z.2) + R i (X z.1 z.2) ≤ g)
    (hjump : ∀ᵐ ω ∂μ, ∀ n ∈ SwitchingCount.truncatedEvents τ m T ω,
      SwitchingTelescoping.switchJump τ ι X u n ω ≤ cost) :
    (∫ ω, timeIntegral R (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) -
      cost * (∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ) ≤
    g * T + (∫ ω, u (ι 0 ω) (X 0 ω) ∂μ) -
      (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) := by
  have hRI := truncated_rate_integrable τ hpath ι hτ hι X hX hXpos T
    hXP R hR hRBound m
  have hNI := truncatedCount_integrable τ hpath hτ m T
  have hj := integral_mono_ae hJI (hNI.const_mul cost)
    (hjump.mono fun ω hω => truncatedJumpSum_le τ ι X u m T ω hω)
  rw [integral_const_mul] at hj
  have hg := integral_mono_ae (hLI.add hRI) (integrable_const g)
    (hgenerator.mono fun z hz => hz (SwitchingLabel.truncatedProcess τ ι m z.1 z.2))
  simp only [Pi.add_apply] at hg
  rw [integral_add hLI hRI] at hg
  have hLfun :
      (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) =
        ∫ z : ℝ≥0 × Ω,
          L (SwitchingLabel.truncatedProcess τ ι m z.1 z.2) (X z.1 z.2)
          ∂(timeMeasure_T T).prod μ :=
    (integral_prod_symm _ hLI).symm
  have hRfun := integral_truncated_timeIntegral τ hpath ι hτ hι X hX hXpos T
    hXP R hR hRBound m
  have hconst : (∫ _z : ℝ≥0 × Ω, g ∂(timeMeasure_T T).prod μ) = g * T := by
    simp [integral_const, measureReal_def, Measure.prod_apply,
      timeMeasure_T, timeMeasure_Ioc, mul_comm]
  rw [hconst, ← hLfun, ← hRfun] at hg
  linarith

/-- DCT for the actual terminal/reward variables and monotone convergence
for the actual count remove the finite switch-index truncation. -/
theorem full_expected_payoff_le
    (hXT : Integrable (X T) μ)
    (hXP : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (u L R : Label → ℝ → ℝ)
    (hu : ∀ i, Measurable (u i)) (hR : ∀ i, Measurable (R i))
    {K C cost g : ℝ}
    (huBound : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|))
    (hRBound : ∀ i y, 0 < y → |R i y| ≤ C * (1 + |y|))
    (hN : Integrable (fun ω => (SwitchingCount.count τ T ω : ℝ)) μ)
    (hLI : ∀ m, Integrable (fun z : ℝ≥0 × Ω =>
      L (SwitchingLabel.truncatedProcess τ ι m z.1 z.2) (X z.1 z.2))
      ((timeMeasure_T T).prod μ))
    (hJI : ∀ m, Integrable (SwitchingTelescoping.truncatedJumpSum τ ι X u m T) μ)
    (hid : ∀ m,
      (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) -
        (∫ ω, u (ι 0 ω) (X 0 ω) ∂μ) =
      (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) +
        (∫ ω, SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω ∂μ))
    (hgenerator : ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (X z.1 z.2) + R i (X z.1 z.2) ≤ g)
    (hjump : ∀ m, ∀ᵐ ω ∂μ, ∀ n ∈ SwitchingCount.truncatedEvents τ m T ω,
      SwitchingTelescoping.switchJump τ ι X u n ω ≤ cost) :
    (∫ ω, timeIntegral R (SwitchingLabel.process τ ι) X T ω -
      cost * (SwitchingCount.count τ T ω : ℝ) ∂μ) ≤
    g * T + (∫ ω, u (ι 0 ω) (X 0 ω) ∂μ) -
      (∫ ω, u (SwitchingLabel.process τ ι T ω) (X T ω) ∂μ) := by
  have hNC : Tendsto
      (fun m => ∫ ω, (SwitchingCount.truncatedCount τ m T ω : ℝ) ∂μ)
      atTop (𝓝 (∫ ω, (SwitchingCount.count τ T ω : ℝ) ∂μ)) := by
    have he (m : ℕ) := integral_congr_ae (truncatedCount_ae_eq_min τ hpath m T)
    simpa only [he] using capped_integral_tendsto
      (SwitchingCount.measurable_count τ hτ T) hN
  have hRC := timeIntegral_expectation_tendsto τ hpath ι hτ hι X hX hXpos T
    hXP R hR hRBound
  have hTC := terminal_integral_tendsto τ hpath ι hτ hι X hX hXpos T
    hXT u hu huBound
  have hle := le_of_tendsto_of_tendsto
    (hRC.sub (hNC.const_mul cost))
    (tendsto_const_nhds.sub hTC)
    (Eventually.of_forall fun m =>
      truncated_expected_payoff_le τ hpath ι hτ hι X hX hXpos T
        hXP u L R hR hRBound m (hLI m) (hJI m) (hid m) hgenerator (hjump m))
  rw [integral_sub
    (full_timeIntegral_integrable τ ι hτ hι X hX hXpos T hXP R hR hRBound)
    (hN.const_mul cost), integral_const_mul]
  exact hle

end FiniteHorizon

/-- The exact output required from a finite-index switched Itô argument.
The actual generator and jump sum must be genuinely integrable. -/
structure FiniteIdentity
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (X : ℝ≥0 → Ω → ℝ) (u L : Label → ℝ → ℝ) : Prop where
  rate_integrable : ∀ T m, Integrable (fun z : ℝ≥0 × Ω =>
    L (SwitchingLabel.truncatedProcess τ ι m z.1 z.2) (X z.1 z.2))
    ((timeMeasure_T T).prod μ)
  jump_integrable : ∀ T m,
    Integrable (SwitchingTelescoping.truncatedJumpSum τ ι X u m T) μ
  identity : ∀ T m,
    (∫ ω, u (SwitchingLabel.truncatedProcess τ ι m T ω) (X T ω) ∂μ) -
      (∫ ω, u (ι 0 ω) (X 0 ω) ∂μ) =
    (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess τ ι m) X T ω ∂μ) +
      (∫ ω, SwitchingTelescoping.truncatedJumpSum τ ι X u m T ω ∂μ)

section Control

variable [IsProbabilityMeasure μ]
  [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level fee : Label → ℝ) (eta cost : ℝ) (hc : 0 < cost)
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {initialLabel : Label}

omit [MeasurableSpace Label] [MeasurableSingletonClass Label] in
/-- The finite menu gives a concrete common linear-growth reward bound. -/
theorem reward_linear_growth (i : Label) (y : ℝ) :
    |Switching.OccupationPremium.reward level fee id eta i y| ≤
      (SwitchingRewardIntegrability.constantBound level fee eta +
        SwitchingRewardIntegrability.stateBound level) * (1 + |y|) := by
  apply (SwitchingRewardIntegrability.abs_reward_le level fee eta i y).trans
  have hC := SwitchingRewardIntegrability.constantBound_nonneg level fee eta
  have hD := SwitchingRewardIntegrability.stateBound_nonneg level
  nlinarith [mul_nonneg hC (abs_nonneg y)]

/-- A full actual policy with finite expected count at each finite horizon.
The bias boundary is removed using the constructed CIR process's proved
uniform first moment. -/
theorem gain_le_of_integrable_counts
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel)
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    {K g : ℝ} (hK : 0 ≤ K)
    (huBound : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|))
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hfinite : FiniteIdentity (μ := μ) p.times p.labels S.process u L)
    (hgenerator : ∀ T, ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (S.process z.1 z.2) +
        Switching.OccupationPremium.reward level fee id eta i (S.process z.1 z.2) ≤ g)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) :
    CIRSwitchingControl.gain S level fee eta cost hc.le p ≤ (g : EReal) := by
  let J : ℝ → ℝ := fun T =>
    ∫ ω, SwitchingRewardIntegrability.runningReward level fee eta p.process S.process
      T.toNNReal ω - cost * (SwitchingCount.count p.times T.toNNReal ω : ℝ) ∂μ
  let Y : ℝ → Ω → ℝ := fun T ω => u (p.process T.toNNReal ω) (S.process T.toNNReal ω)
  have hpath : ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => p.times (n + 1) ω) ∧
      SwitchingCount.NoAccumulation p.times ω := p.ordered.and p.no_accumulation
  have hR : ∀ i, Measurable (Switching.OccupationPremium.reward level fee id eta i) := by
    intro i
    exact measurable_const.sub (measurable_id.const_mul _)
  have hfiniteBound : ∀ T : ℝ, 0 < T →
      J T ≤ g * T + u initialLabel x - ∫ ω, Y T ω ∂μ := by
    intro T hT
    have hb := full_expected_payoff_le p.times hpath p.labels p.times_measurable
      p.labels_measurable S.process S.measurable S.positive T.toNNReal
      (S.integrable _) (S.integrable_prod _)
      u L (Switching.OccupationPremium.reward level fee id eta) hu hR huBound
      (fun i y _ => reward_linear_growth level fee eta i y) (hN _)
      (hfinite.rate_integrable _) (hfinite.jump_integrable _) (hfinite.identity _)
      (hgenerator _) (fun m => ae_of_all _ (fun ω n _ => by
        exact hstrip (p.labels (n - 1) ω) (p.labels n ω)
          (S.process (SwitchingTelescoping.eventTime p.times n ω) ω)
          (S.positive _ _)))
    have hinitial :
        (∫ ω, u (p.labels 0 ω) (S.process 0 ω) ∂μ) = u initialLabel x := by
      simp only [p.initial_label, S.initial, integral_const, probReal_univ, one_smul]
    simpa only [J, Y, CIRSwitchingControl.Policy.process,
      SwitchingRewardIntegrability.runningReward, SwitchingRewardIntegrability.rewardRate,
      timeIntegral, Real.coe_toNNReal _ hT.le, hinitial] using hb
  have hYm : ∀ T, 0 ≤ T → AEStronglyMeasurable (Y T) μ := by
    intro T _
    exact (selected_measurable u hu
      (p.process_measurable.comp (measurable_prodMk_left (x := T.toNNReal)))
      (S.measurable.comp (measurable_prodMk_left (x := T.toNNReal)))).aestronglyMeasurable
  have hYb : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ,
      |Y T ω| ≤ K * (1 + S.process T.toNNReal ω) := by
    intro T _
    exact ae_of_all _ (fun ω => by
      simpa only [Y, abs_of_pos (S.positive T.toNNReal ω)] using
        huBound (p.process T.toNNReal ω) (S.process T.toNNReal ω) (S.positive _ _))
  have hm : ∀ T : ℝ, 0 ≤ T → (∫ ω, S.process T.toNNReal ω ∂μ) ≤ max 1 x := by
    intro T _
    exact (integral_mono (S.integrable _) (S.integrable _).abs
      (fun ω => le_abs_self _)).trans (S.uniform_abs_mean _)
  have hbound := Switching.FiniteHorizonVerification.liminf_average_le_of_moment_bound
    hK (fun T _ => S.integrable T.toNNReal) hYm hYb hm hfiniteBound
  have he : (fun T : ℝ =>
      CIRSwitchingControl.finiteGain S level fee eta cost hc.le p T.toNNReal /
        (T : EReal)) = fun T : ℝ => ((J T / T : ℝ) : EReal) := by
    funext T
    rw [CIRSwitchingControl.finiteGain_eq_integral S level fee eta cost hc.le p _ (hN _)]
    rfl
  simpa only [CIRSwitchingControl.gain, he] using hbound

/-- All actual policies are covered. A policy with infinite expected count
at any finite horizon has gain `⊥`; otherwise genuine count integrability is
derived from its finite nonnegative integral before using the previous theorem. -/
theorem gain_le
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel)
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    {K g : ℝ} (hK : 0 ≤ K)
    (huBound : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|))
    (hfinite : FiniteIdentity (μ := μ) p.times p.labels S.process u L)
    (hgenerator : ∀ T, ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (S.process z.1 z.2) +
        Switching.OccupationPremium.reward level fee id eta i (S.process z.1 z.2) ≤ g)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) :
    CIRSwitchingControl.gain S level fee eta cost hc.le p ≤ (g : EReal) := by
  by_cases hbad : ∃ T : ℝ≥0,
      (∫⁻ ω, (SwitchingCount.count p.times T ω : ℝ≥0∞) ∂μ) = ∞
  · obtain ⟨T, hT⟩ := hbad
    rw [CIRSwitchingControl.gain_eq_bot_of_infinite_count S level fee eta cost hc p hT]
    exact bot_le
  · have hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ := by
      intro T
      have hm : Measurable (fun ω => (SwitchingCount.count p.times T ω : ℝ≥0∞)) :=
        (measurable_of_countable ((↑) : ℕ → ℝ≥0∞)).comp
          (SwitchingCount.measurable_count p.times p.times_measurable T)
      have hn : (∫⁻ ω, (SwitchingCount.count p.times T ω : ℝ≥0∞) ∂μ) ≠ ∞ :=
        fun ht => hbad ⟨T, ht⟩
      simpa only [ENNReal.toReal_natCast] using
        integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn
    exact gain_le_of_integrable_counts S level fee eta cost hc p u L hu hK huBound
      hN hfinite hgenerator hstrip

/-- Bounded bias slopes are used to derive, rather than assume, the common
linear-growth boundary estimate. -/
theorem gain_le_of_bounded_slopes
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel)
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C)
    {g : ℝ}
    (hfinite : FiniteIdentity (μ := μ) p.times p.labels S.process u L)
    (hgenerator : ∀ T, ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (S.process z.1 z.2) +
        Switching.OccupationPremium.reward level fee id eta i (S.process z.1 z.2) ≤ g)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) :
    CIRSwitchingControl.gain S level fee eta cost hc.le p ≤ (g : EReal) := by
  obtain ⟨K, hK, hb⟩ := CIRConstructedMean.finite_family_linear_growth u hdiff hslope
  apply gain_le S level fee eta cost hc p u L hu hK ?_ hfinite hgenerator hstrip
  intro i y hy
  simpa only [abs_of_pos hy] using hb i y hy

/-- The supremum retains every admissible policy, including policies whose
finite-horizon expected count is infinite. The finite Itô identities remain
explicit obligations for the stochastic bridge. -/
theorem value_le_of_bounded_slopes
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ C)
    {g : ℝ}
    (hfinite : ∀ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel,
      FiniteIdentity (μ := μ) p.times p.labels S.process u L)
    (hgenerator : ∀ T, ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i,
      L i (S.process z.1 z.2) +
        Switching.OccupationPremium.reward level fee id eta i (S.process z.1 z.2) ≤ g)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost) :
    CIRSwitchingControl.value S level fee eta cost hc.le 𝓕 initialLabel ≤ (g : EReal) :=
  CIRSwitchingControl.value_le S level fee eta cost hc.le (fun p =>
    gain_le_of_bounded_slopes S level fee eta cost hc p u L hu hdiff hslope
      (hfinite p) hgenerator hstrip)

end Control

end ItoPort.StochasticVerificationLimit
