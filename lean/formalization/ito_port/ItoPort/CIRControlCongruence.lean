import ItoPort.CIRSwitchingControl

/-!
# Actual control objectives under common-event equality of CIR paths

Two solution records may use different driver, parameter, and initial-value
type indices. If their actual state paths agree on one event for every time,
then every fixed policy in the same supplied filtration has the same running
reward and net payoff. The positive and negative lower integrals defining the
one-sided extended expectation agree separately. Thus no finite expected
switch-count hypothesis is needed, including in the minus-infinite branch.

The actual long-run liminf and the supremum over the unchanged policy class
are consequently equal. This is a transport theorem; process equality is an
explicit input to be supplied by a separate pathwise-uniqueness theorem.
-/

noncomputable section
namespace ItoPort.CIRControlCongruence

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A.e. equality preserves the actual one-sided extended expectation,
without requiring the negative part to be integrable. -/
theorem expectation_congr_ae {Y Z : Ω → ℝ}
    {hY : AEStronglyMeasurable Y μ} {hZ : AEStronglyMeasurable Z μ}
    {hYpos : Integrable (fun ω => max (Y ω) 0) μ}
    {hZpos : Integrable (fun ω => max (Z ω) 0) μ}
    (he : Y =ᵐ[μ] Z) :
    ExtendedPayoff.expectation μ Y hY hYpos = ExtendedPayoff.expectation μ Z hZ hZpos := by
  have hp : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ :=
    lintegral_congr_ae (he.mono fun _ h => congrArg ENNReal.ofReal h)
  have hn : (∫⁻ ω, ENNReal.ofReal (-Y ω) ∂μ) = ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂μ :=
    lintegral_congr_ae (he.mono fun _ h => congrArg (fun r : ℝ => ENNReal.ofReal (-r)) h)
  simp only [ExtendedPayoff.expectation, hp, hn]

section Rewards

variable (level fee : Label → ℝ) (eta cost : ℝ)
  (α : ℝ≥0 → Ω → Label) {X Y : ℝ≥0 → Ω → ℝ}
  (hprocess : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, X t ω = Y t ω)

include hprocess in
theorem rewardRate_eq_all_times :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      SwitchingRewardIntegrability.rewardRate level fee eta α X t ω =
        SwitchingRewardIntegrability.rewardRate level fee eta α Y t ω := by
  filter_upwards [hprocess] with ω hω t
  simp only [SwitchingRewardIntegrability.rewardRate, hω t]

include hprocess in
/-- The same event works for every accumulated-reward horizon. -/
theorem runningReward_eq_all_horizons :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingRewardIntegrability.runningReward level fee eta α X T ω =
        SwitchingRewardIntegrability.runningReward level fee eta α Y T ω := by
  filter_upwards [rewardRate_eq_all_times level fee eta α hprocess] with ω hω T
  unfold SwitchingRewardIntegrability.runningReward
  exact integral_congr_ae (ae_of_all _ hω)

include hprocess in
/-- The actual count is identical because the indexed policy is unchanged.
Every indexed intervention remains charged, including coincident ones. -/
theorem netPayoff_eq_all_horizons (τ : ℕ → Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      ExtendedPayoff.payoff cost
        (SwitchingRewardIntegrability.runningReward level fee eta α X T)
        (SwitchingCount.count τ T) ω =
      ExtendedPayoff.payoff cost
        (SwitchingRewardIntegrability.runningReward level fee eta α Y T)
        (SwitchingCount.count τ T) ω := by
  filter_upwards [runningReward_eq_all_horizons level fee eta α hprocess] with ω hω T
  simp only [ExtendedPayoff.payoff, hω T]

end Rewards

section Solutions

variable [IsProbabilityMeasure μ]
  [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  {B₁ B₂ : ℝ≥0 → Ω → ℝ}
  {hBmeas₁ : ∀ t, Measurable (B₁ t)} {hBmeas₂ : ∀ t, Measurable (B₂ t)}
  {F₁ F₂ x₁ x₂ : ℝ}
  (S₁ : CIRConstructedProcess.Solution (μ := μ) hBmeas₁ F₁ x₁)
  (S₂ : CIRConstructedProcess.Solution (μ := μ) hBmeas₂ F₂ x₂)
  (level fee : Label → ℝ) (eta cost : ℝ) (hc : 0 ≤ cost)
  (hprocess : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, S₁.process t ω = S₂.process t ω)
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}

include hprocess in
/-- Equal actual paths also identify the initial-state indices; this is a
consequence rather than an additional transport premise. -/
theorem initial_eq : x₁ = x₂ := by
  obtain ⟨ω, hω⟩ := hprocess.exists
  simpa only [S₁.initial, S₂.initial] using hω 0

omit [Fintype Label] [MeasurableSingletonClass Label] in
include hprocess in
theorem runningReward_ae_eq
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    SwitchingRewardIntegrability.runningReward level fee eta p.process S₁.process T =ᵐ[μ]
      SwitchingRewardIntegrability.runningReward level fee eta p.process S₂.process T :=
  (runningReward_eq_all_horizons level fee eta p.process hprocess).mono fun _ h => h T

omit [Fintype Label] [MeasurableSingletonClass Label] in
include hprocess in
theorem expected_runningReward_eq
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    (∫ ω, SwitchingRewardIntegrability.runningReward level fee eta p.process S₁.process T ω ∂μ) =
      ∫ ω, SwitchingRewardIntegrability.runningReward level fee eta p.process S₂.process T ω ∂μ :=
  integral_congr_ae (runningReward_ae_eq S₁ S₂ level fee eta hprocess p T)

include hprocess in
/-- Equality of the actual extended finite-horizon gains, retaining policies
whose finite-horizon expected switching count is infinite. -/
theorem finiteGain_eq
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) (T : ℝ≥0) :
    CIRSwitchingControl.finiteGain S₁ level fee eta cost hc p T =
      CIRSwitchingControl.finiteGain S₂ level fee eta cost hc p T := by
  unfold CIRSwitchingControl.finiteGain SwitchingRewardIntegrability.expectedGain
    InfiniteCountLongRun.switchingExpectedGain InfiniteCountLongRun.expectedGain
  apply expectation_congr_ae
  exact (netPayoff_eq_all_horizons level fee eta cost p.process hprocess p.times).mono
    (fun _ h => h T)

include hprocess in
/-- The deterministic-time liminf of extended expected payoff per unit time
is exactly preserved. -/
theorem gain_eq (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain S₁ level fee eta cost hc p =
      CIRSwitchingControl.gain S₂ level fee eta cost hc p := by
  unfold CIRSwitchingControl.gain
  congr 1
  funext T
  rw [finiteGain_eq S₁ S₂ level fee eta cost hc hprocess p T.toNNReal]

include hprocess in
/-- The policy type is the same supplied filtration and initial label on both
sides; its full supremum, with no expected-count restriction, is preserved. -/
theorem value_eq (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) :
    CIRSwitchingControl.value S₁ level fee eta cost hc 𝓕 initialLabel =
      CIRSwitchingControl.value S₂ level fee eta cost hc 𝓕 initialLabel := by
  unfold CIRSwitchingControl.value
  exact iSup_congr (fun p => gain_eq S₁ S₂ level fee eta cost hc hprocess p)

include hprocess in
/-- A proved canonical-model upper bound can be transported verbatim. -/
theorem value_le_iff (𝓕 : Filtration ℝ≥0 mΩ) (initialLabel : Label) (g : EReal) :
    CIRSwitchingControl.value S₁ level fee eta cost hc 𝓕 initialLabel ≤ g ↔
      CIRSwitchingControl.value S₂ level fee eta cost hc 𝓕 initialLabel ≤ g := by
  rw [value_eq S₁ S₂ level fee eta cost hc hprocess 𝓕 initialLabel]

include hprocess in
/-- The same actual indexed policy attains the supremum on one model exactly
when it attains it on the other. -/
theorem optimal_iff (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain S₁ level fee eta cost hc p =
        CIRSwitchingControl.value S₁ level fee eta cost hc 𝓕 initialLabel ↔
      CIRSwitchingControl.gain S₂ level fee eta cost hc p =
        CIRSwitchingControl.value S₂ level fee eta cost hc 𝓕 initialLabel := by
  rw [gain_eq S₁ S₂ level fee eta cost hc hprocess p,
    value_eq S₁ S₂ level fee eta cost hc hprocess 𝓕 initialLabel]

end Solutions
end ItoPort.CIRControlCongruence
