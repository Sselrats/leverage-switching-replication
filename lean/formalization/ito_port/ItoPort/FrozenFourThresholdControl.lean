import ItoPort.FourThresholdPolicy
import ItoPort.CalibratedPolicyGain
import ItoPort.CIRSwitchingIto
import ItoPort.ControlPremiumRate
import ItoPort.FourThresholdReward
import ItoPort.FrozenFourThresholdBias
import ItoPort.FourThresholdLeverage

/-!
# Actual control by a fixed ordered four-threshold policy

The recursive policy below depends on its four thresholds and the CIR state,
but not on the premium or on a free-boundary root equation. Analytic Poisson
biases supply its holding and jump calibration. Genuine expected Itô
identities then derive finite expected intervention counts and deterministic-
time average payoff limits. No regeneration or expected hitting-time formula
is an input.
-/

noncomputable section
namespace ItoPort.FrozenFourThresholdControl

open Switching MeasureTheory ProbabilityTheory Filter Set
open Switching.FourThresholdOccupation
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {gamma a zeta beta : ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

/-- The same actual policy is used at every premium. Its initial mode is
aligned with the prescribed state, including possible time-zero interventions. -/
def actualPolicy (ho : Ordered gamma a zeta beta) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (FourThresholdPolicy.initialMode a x) :=
  FourThresholdPolicy.policy gamma a zeta beta ho.gamma_lt_entry
    ho.entry_lt_middle ho.middle_lt_exit (S).process
    (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x

local notation "P" => actualPolicy hBF hBmeas hBcont hnull F x hF hx

include hnull

/-- The actual finite-index Itô theorem supplies the expected identity;
there is no expected-count or stochastic-decomposition premise. -/
theorem finite_expected_identity (u : Fin 3 → ℝ → ℝ) (R : CIRSwitchingIto.Regularity F u)
    {initial : Fin 3} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (T : ℝ≥0) (m : ℕ) :
    (∫ outcome, u (SwitchingLabel.truncatedProcess p.times p.labels m T outcome)
      ((S).process T outcome) ∂μ) - u initial x =
      (∫ outcome, CalibratedSwitchingLimit.timeIntegral (CIRSwitchingIto.rate R)
        (SwitchingLabel.truncatedProcess p.times p.labels m) (S).process T outcome ∂μ) +
      ∫ outcome, SwitchingTelescoping.truncatedJumpSum p.times p.labels (S).process u m T outcome ∂μ := by
  have he := (CIRSwitchingIto.finite_identity_at hBF hBmeas hBcont hnull
    F x hF hx R p T m).2
  have hinitial : (∫ outcome, u (p.labels 0 outcome)
      (CIRUnclippedPath.process hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx 0 outcome) ∂μ) =
      u initial x := by
    simp [p.initial_label, CIRUnclippedPath.process_zero]
  simpa only [CIRConstructedProcess.construct, hinitial] using he

/-- Contact equalities are applied to the actual recursively constructed
switch states, including finite positive-index interventions at time zero. -/
theorem jump_of_contact (ho : Ordered gamma a zeta beta) (u : Fin 3 → ℝ → ℝ) (cost : ℝ)
    (hcontact : ∀ i j y, FourThresholdPolicy.Transition gamma a zeta beta i j y →
      u j y - u i y = cost) :
    ∀ᵐ outcome ∂μ, ∀ n : ℕ, 1 ≤ n → (P ho).times n outcome < ⊤ →
      SwitchingTelescoping.switchJump (P ho).times (P ho).labels (S).process u n outcome = cost := by
  apply ae_of_all
  intro outcome n hn hfinite
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hevent : SwitchingTelescoping.eventTime (P ho).times (m + 1) outcome = t := by
    simp only [SwitchingTelescoping.eventTime, Nat.add_one_ne_zero, ite_false, ← ht]
    rfl
  have hc := FourThresholdPolicy.policy_transition (μ := μ) gamma a zeta beta ho.gamma_lt_entry
    ho.entry_lt_middle ho.middle_lt_exit (S).process
    (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x ht.symm
  change u ((P ho).labels (m + 1) outcome)
      ((S).process (SwitchingTelescoping.eventTime (P ho).times (m + 1) outcome) outcome) -
    u ((P ho).labels m outcome)
      ((S).process (SwitchingTelescoping.eventTime (P ho).times (m + 1) outcome) outcome) = cost
  rw [hevent]
  exact hcontact _ _ _ hc

/-- The holding ODE is transferred through actual continuation geometry.
Both finite exceptional sets are removed using the actual CIR occupation
result, rather than a presumed state density or assumed calibration. -/
theorem holding_of_generator (ho : Ordered gamma a zeta beta)
    (u : Fin 3 → ℝ → ℝ) (R : CIRSwitchingIto.Regularity F u) (D : Finset ℝ)
    (eta g : ℝ)
    (hode : ∀ i y, 0 < y → y ∉ D →
      FourThresholdPolicy.ContinuationClosed gamma a zeta beta i y →
      GeneratorIdentity.generator F (u i) y +
        GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) y = g)
    (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      CIRSwitchingIto.rate R ((P ho).process z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate CompatibleMeasureCertificate.levels (fun _ => 0)
          eta (P ho).process (S).process z.1 z.2 = g := by
  classical
  let E := D ∪ Finset.univ.biUnion R.knots
  have he := CIRSingletonOccupation.ae_avoid_countable hBF.toIsPreBrownianReal hBmeas hBcont
    F x hF hx T E.finite_toSet.countable
  filter_upwards [he] with z hz
  have hD : (S).process z.1 z.2 ∉ D := by
    intro hd
    exact hz (Finset.mem_union_left _ hd)
  have hR : (S).process z.1 z.2 ∉ R.knots ((P ho).process z.1 z.2) := by
    intro hd
    exact hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(P ho).process z.1 z.2, Finset.mem_univ _, hd⟩))
  have hgeometry := (FourThresholdPolicy.policy_holding (μ := μ) gamma a zeta beta ho.gamma_lt_entry
    ho.entry_lt_middle ho.middle_lt_exit (S).process
    (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x (S).initial z.1 z.2).closed
  have hr : SwitchingRewardIntegrability.rewardRate CompatibleMeasureCertificate.levels
      (fun _ => 0) eta (P ho).process (S).process z.1 z.2 =
      GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels ((P ho).process z.1 z.2))
        ((S).process z.1 z.2) := by
    rw [SwitchingRewardIntegrability.rewardRate_eq]
    unfold GeneratorIdentity.reward
    ring
  rw [hr, CIRSwitchingIto.rate_eq_generator R _ ((S).positive z.1 z.2) hR]
  exact hode _ _ ((S).positive z.1 z.2) hD hgeometry

/-- A reusable analytic-to-actual-policy bridge. Its inputs are finite-contact
regularity, pointwise holding ODEs and four contact equalities, not stochastic
formulas, expected counts or the desired long-run gain. -/
theorem policy_gain_of_analytic_calibration (ho : Ordered gamma a zeta beta)
    (u : Fin 3 → ℝ → ℝ) (R : CIRSwitchingIto.Regularity F u)
    (hC1 : ∀ i, ContDiff ℝ 1 (u i)) (D : Finset ℝ) (eta g cost : ℝ) (hc : 0 < cost)
    (hode : ∀ i y, 0 < y → y ∉ D →
      FourThresholdPolicy.ContinuationClosed gamma a zeta beta i y →
      GeneratorIdentity.generator F (u i) y +
        GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) y = g)
    (hcontact : ∀ i j y, FourThresholdPolicy.Transition gamma a zeta beta i j y →
      u j y - u i y = cost) :
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count (P ho).times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le (P ho) t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le (P ho) = (g : EReal) := by
  exact CalibratedPolicyGain.gain_eq_of_finite_ito S (P ho) u (CIRSwitchingIto.rate R)
    (fun i => (hC1 i).continuous.measurable)
    (fun i y _ => (hC1 i).differentiable one_ne_zero y)
    (fun i => ⟨R.slopeConstant, R.slope_nonneg, R.slope_bound i⟩)
    (CIRSwitchingIto.rate_measurable R)
    (fun i y _ => CIRSwitchingIto.rate_abs_le R i y)
    CompatibleMeasureCertificate.levels (fun _ => 0) eta g cost hc
    (jump_of_contact hBF hBmeas hBcont hnull F x hF hx ho u cost hcontact)
    (finite_expected_identity hBF hBmeas hBcont hnull F x hF hx u R (P ho))
    (holding_of_generator hBF hBmeas hBcont hnull F x hF hx ho u R D eta g hode)

omit [IsProbabilityMeasure μ] hnull in
/-- The Poisson construction's number is exactly the actual balanced-measure
objective, with the same physical levels and zero fees. -/
theorem bias_gain_eq_measureGain (ho : Ordered gamma a zeta beta) (eta cost : ℝ) :
    FrozenFourThresholdBias.gain F eta cost gamma a zeta beta =
      BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
        (FourThresholdOccupation.policy hF ho) eta := by
  unfold FrozenFourThresholdBias.gain BalancedPremium.gain BalancedPremium.occupation
    BalancedPremium.switching FourThresholdOccupation.policy
  congr 1
  funext i y
  simp only [OccupationPremium.reward, GeneratorIdentity.reward, id_eq]
  ring

/-- Every fixed positive ordered quadruple gives an actual admissible policy
with finite expected counts and the displayed occupation gain. The premium
may be any real number; no contact or free-boundary root equations occur. -/
theorem policy_gain (ho : Ordered gamma a zeta beta) (eta cost : ℝ) (hc : 0 < cost) :
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count (P ho).times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le (P ho) t.toNNReal / (t : EReal)) atTop
        (𝓝 (BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
          (FourThresholdOccupation.policy hF ho) eta : EReal)) ∧
      CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le (P ho) =
          (BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
            (FourThresholdOccupation.policy hF ho) eta : EReal) := by
  obtain ⟨R⟩ := FrozenFourThresholdBias.bias_regularity hF ho eta cost
  have hh := policy_gain_of_analytic_calibration hBF hBmeas hBcont hnull F x hF hx ho
    (FrozenFourThresholdBias.bias F eta cost gamma a zeta beta) R
    (FrozenFourThresholdBias.bias_C1 hF ho eta cost)
    (FrozenFourThresholdBias.knots gamma a zeta beta) eta
    (FrozenFourThresholdBias.gain F eta cost gamma a zeta beta) cost hc
    (fun i y hy hn hg => FrozenFourThresholdBias.generator_eq_of_holding
      hF ho eta cost i hy hn hg.1 hg.2.1 hg.2.2)
    (fun _ _ _ ht => FrozenFourThresholdBias.jump_eq_of_contact hF ho eta cost ht)
  simpa only [bias_gain_eq_measureGain F hF ho eta cost] using hh

/-- A change of the prescribed initial label adds at most one genuine
intervention at time zero and preserves the proved average gain. -/
theorem initialized_policy_gain (ho : Ordered gamma a zeta beta) (eta cost : ℝ)
    (hc : 0 < cost) (initial : Fin 3) :
    let q := PolicyInitializationGain.transfer (P ho) initial
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count q.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le q t.toNNReal / (t : EReal)) atTop
        (𝓝 (BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
          (FourThresholdOccupation.policy hF ho) eta : EReal)) ∧
      CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le q =
          (BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
            (FourThresholdOccupation.policy hF ho) eta : EReal) := by
  obtain ⟨hN, hlim, hg⟩ := policy_gain hBF hBmeas hBcont hnull F x hF hx ho eta cost hc
  refine ⟨fun T => (PolicyInitializationGain.transfer_count_integrable_iff (P ho) initial T).mpr
    (hN T), ?_, ?_⟩
  · exact PolicyInitializationGain.average_transfer_tendsto S CompatibleMeasureCertificate.levels
      (fun _ => 0) eta cost hc.le (P ho) initial hlim
  · exact (PolicyInitializationGain.gain_transfer S CompatibleMeasureCertificate.levels
      (fun _ => 0) eta cost hc.le (P ho) initial).trans hg

/-- Expected time-average leverage is derived by subtracting the genuine
finite-horizon payoff identities at premiums zero and one. In particular it
is not identified with a measure occupation by assumption. -/
theorem expectedExposure_tendsto (ho : Ordered gamma a zeta beta) (cost : ℝ) (hc : 0 < cost) :
    Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure (P ho)
      CompatibleMeasureCertificate.levels t.toNNReal / t) atTop
      (𝓝 (BalancedPremium.meanLeverage (FourThresholdOccupation.policy hF ho)
        CompatibleMeasureCertificate.levels)) := by
  obtain ⟨hN, hzero, _⟩ := policy_gain hBF hBmeas hBcont hnull F x hF hx ho 0 cost hc
  have hone := (policy_gain hBF hBmeas hBcont hnull F x hF hx ho 1 cost hc).2.1
  have hzeroR := ControlCountRate.payoff_average_tendsto S (P ho)
    CompatibleMeasureCertificate.levels (fun _ => 0) 0 cost hc.le hN hzero
  have honeR := ControlCountRate.payoff_average_tendsto S (P ho)
    CompatibleMeasureCertificate.levels (fun _ => 0) 1 cost hc.le hN hone
  have hs : BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
      (FourThresholdOccupation.policy hF ho) 1 -
      BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
      (FourThresholdOccupation.policy hF ho) 0 =
      BalancedPremium.meanLeverage (FourThresholdOccupation.policy hF ho)
        CompatibleMeasureCertificate.levels := by
    rw [BalancedPremium.gain_affine hF _ _ cost _ 0 1]
    ring
  have h := honeR.sub hzeroR
  rw [hs] at h
  apply h.congr
  intro t
  rw [ControlPremiumRate.payoff_premium_affine S (P ho) CompatibleMeasureCertificate.levels
    (fun _ => 0) 0 1 cost t.toNNReal (hN _)]
  ring

/-- The exposure limit is the explicit four-threshold coefficient in the
paper, calculated from the actual normalized occupation measures. -/
theorem expectedExposure_tendsto_ellQ (ho : Ordered gamma a zeta beta)
    (cost : ℝ) (hc : 0 < cost) :
    Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure (P ho)
      CompatibleMeasureCertificate.levels t.toNNReal / t) atTop
      (𝓝 (FourThresholdLeverage.ellQ F gamma a zeta beta)) := by
  simpa only [FourThresholdLeverage.meanLeverage_eq hF ho] using
    expectedExposure_tendsto hBF hBmeas hBcont hnull F x hF hx ho cost hc

/-- The same frozen actual policy has affine gain at every real premium,
with the slope proved above as its expected exposure rate. -/
theorem frozen_gain_affine (ho : Ordered gamma a zeta beta) (cost : ℝ) (hc : 0 < cost)
    (nominal premium : ℝ) :
    CIRSwitchingControl.gain S CompatibleMeasureCertificate.levels (fun _ => 0)
      premium cost hc.le (P ho) =
      ((BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
        (FourThresholdOccupation.policy hF ho) nominal +
          (premium - nominal) * FourThresholdLeverage.ellQ F gamma a zeta beta : ℝ) : EReal) := by
  obtain ⟨hN, hlim, _⟩ := policy_gain hBF hBmeas hBcont hnull F x hF hx ho nominal cost hc
  exact ControlPremiumRate.gain_affine_of_rate S (P ho) CompatibleMeasureCertificate.levels
    (fun _ => 0) nominal cost hc.le hN hlim
    (expectedExposure_tendsto_ellQ hBF hBmeas hBcont hnull F x hF hx ho cost hc) premium

/-- Finite initial-label correction preserves the same actual exposure limit.
This is again derived from the two genuine premium-payoff limits. -/
theorem initialized_expectedExposure_tendsto_ellQ (ho : Ordered gamma a zeta beta)
    (cost : ℝ) (hc : 0 < cost) (initial : Fin 3) :
    Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure
      (PolicyInitializationGain.transfer (P ho) initial)
      CompatibleMeasureCertificate.levels t.toNNReal / t) atTop
      (𝓝 (FourThresholdLeverage.ellQ F gamma a zeta beta)) := by
  let q := PolicyInitializationGain.transfer (P ho) initial
  obtain ⟨hN, hzero, _⟩ := initialized_policy_gain hBF hBmeas hBcont hnull
    F x hF hx ho 0 cost hc initial
  have hone := (initialized_policy_gain hBF hBmeas hBcont hnull
    F x hF hx ho 1 cost hc initial).2.1
  have hzeroR := ControlCountRate.payoff_average_tendsto S q
    CompatibleMeasureCertificate.levels (fun _ => 0) 0 cost hc.le hN hzero
  have honeR := ControlCountRate.payoff_average_tendsto S q
    CompatibleMeasureCertificate.levels (fun _ => 0) 1 cost hc.le hN hone
  have hs : BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
      (FourThresholdOccupation.policy hF ho) 1 -
      BalancedPremium.gain CompatibleMeasureCertificate.levels (fun _ => 0) cost
      (FourThresholdOccupation.policy hF ho) 0 =
      FourThresholdLeverage.ellQ F gamma a zeta beta := by
    rw [FourThresholdLeverage.gain_affine hF ho cost 0 1]
    ring
  have h := honeR.sub hzeroR
  rw [hs] at h
  apply h.congr
  intro t
  rw [ControlPremiumRate.payoff_premium_affine S q CompatibleMeasureCertificate.levels
    (fun _ => 0) 0 1 cost t.toNNReal (hN _)]
  ring

end ItoPort.FrozenFourThresholdControl
