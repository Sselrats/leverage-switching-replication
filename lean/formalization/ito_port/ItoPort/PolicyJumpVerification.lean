import ItoPort.StochasticVerificationLimit

/-!
# Verification along the actual interventions of a policy

Only jumps that the given policy actually makes must satisfy the switching
inequality. All indexed interventions, including simultaneous and time-zero
jumps, remain charged. Infinite expected counts retain the extended gain.
The finite stochastic identities are explicit here and discharged by the
actual CIR switching Ito theorem in the concrete consumers.
-/

noncomputable section
namespace ItoPort.PolicyJumpVerification
open MeasureTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open CalibratedSwitchingLimit StochasticVerificationLimit
open scoped NNReal ENNReal Topology BigOperators

variable {Ω Label : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section Control

variable [IsProbabilityMeasure μ]
  [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (level fee : Label → ℝ) (eta cost : ℝ) (hc : 0 < cost)
  {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {initialLabel : Label}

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
    (hjump : ∀ T m, ∀ᵐ ω ∂μ, ∀ n ∈ SwitchingCount.truncatedEvents p.times m T ω,
      SwitchingTelescoping.switchJump p.times p.labels S.process u n ω ≤ cost) :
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
      (hgenerator _) (hjump _)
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
    (hjump : ∀ T m, ∀ᵐ ω ∂μ, ∀ n ∈ SwitchingCount.truncatedEvents p.times m T ω,
      SwitchingTelescoping.switchJump p.times p.labels S.process u n ω ≤ cost) :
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
      hN hfinite hgenerator hjump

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
    (hjump : ∀ T m, ∀ᵐ ω ∂μ, ∀ n ∈ SwitchingCount.truncatedEvents p.times m T ω,
      SwitchingTelescoping.switchJump p.times p.labels S.process u n ω ≤ cost) :
    CIRSwitchingControl.gain S level fee eta cost hc.le p ≤ (g : EReal) := by
  obtain ⟨K, hK, hb⟩ := CIRConstructedMean.finite_family_linear_growth u hdiff hslope
  apply gain_le S level fee eta cost hc p u L hu hK ?_ hfinite hgenerator hjump
  intro i y hy
  simpa only [abs_of_pos hy] using hb i y hy

end Control
end ItoPort.PolicyJumpVerification
