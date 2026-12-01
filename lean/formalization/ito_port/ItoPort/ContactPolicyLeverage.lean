import ItoPort.TransverseContactControl
import ItoPort.FrozenFourThresholdControl

/-!
# The two actual optimizing policies' expected leverage at contact

Both average exposures refer to the same actual policies whose counts and
payoffs are proved here. The four-threshold slope is calculated from the
fixed policy's occupation formula and actual exposure convergence; it is not
inferred from differentiability of the kinked full-menu value.
-/

noncomputable section
namespace ItoPort.ContactPolicyLeverage

open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl ContactBranches
open scoped NNReal ENNReal Topology

section Exposure
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {𝓕 : Filtration ℝ≥0 mΩ}

/-- Charged initialization changes no selected holding level, even at zero,
so the actual expected accumulated exposure is exactly preserved. -/
theorem expectedExposure_transfer {j : Fin 3} (p : Policy (μ := μ) 𝓕 j)
    (initial : Fin 3) (level : Fin 3 → ℝ) (T : ℝ≥0) :
    ControlPremiumRate.expectedExposure (PolicyInitializationGain.transfer p initial) level T =
      ControlPremiumRate.expectedExposure p level T := by
  rw [ControlPremiumRate.expectedExposure_eq, ControlPremiumRate.expectedExposure_eq]
  apply integral_congr_ae
  filter_upwards [ContactCoattainment.transfer_process p initial] with outcome hp
  exact integral_congr_ae (ae_of_all _ fun t => congrArg level (hp t))

/-- Physical outer-level exposure is preserved by the actual full-menu
embedding and its charged initialization. -/
theorem expectedExposure_outer {j : Fin 2} (p : Policy (μ := μ) 𝓕 j)
    (initial : Fin 3) (T : ℝ≥0) :
    ControlPremiumRate.expectedExposure
        (ControlMenuMonotonicity.embedWithInitial p ContactCoattainment.outerEmbedding
          ContactCoattainment.outerEmbedding_injective initial)
        CompatibleMeasureCertificate.levels T =
      ControlPremiumRate.expectedExposure p (PairBandValue.levels 1 3) T := by
  rw [ControlPremiumRate.expectedExposure_eq, ControlPremiumRate.expectedExposure_eq]
  apply integral_congr_ae
  filter_upwards [ContactCoattainment.outer_process p initial] with outcome hp
  apply integral_congr_ae
  filter_upwards [] with t
  rw [hp t, ContactCoattainment.outerEmbedding_level]

end Exposure

/-- At the actual active middle-pair roots, the fixed-policy occupation
coefficient is the contact derivative's literal formula. -/
theorem ellQ_eq_contactSlope {F eta cost g gamma a u zeta b beta : ℝ}
    (h : RootOrder F eta g (auxLevel F cost eta) gamma a u zeta b beta)
    (hc : 0 < cost) (h23 : PairPremiumRegularity.Active F cost 2 3 eta) :
    FourThresholdLeverage.ellQ F gamma a zeta beta =
      ContactTransition.contactSlope F gamma a beta (middleSlope F cost eta - 2) := by
  rw [FourThresholdLeverage.ellQ_eq_actual_middleSlope h hc h23]
  unfold ContactTransition.contactSlope
  rw [ContactArea.E_sub_eq_duration h.parameter h.a_pos h.beta_pos]

section ActualControl
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost gamma a u zeta b beta : ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels

include hnull

/-- The concrete initialized fixed four-threshold policy has calibrated
actual gain and its own expected mean leverage, with all count and payoff
limits attached to this same policy. -/
theorem four_contact_performance
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (initial : Fin 3) :
    let ho := FourThresholdReward.ordered_of_rootOrder h
    let p := PolicyInitializationGain.transfer
      (FrozenFourThresholdControl.actualPolicy hBF hBmeas hBcont hnull F x hF hx ho) initial
    TransverseContactControl.Performance S eta cost (outerGain F cost eta) hc p ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure p levels t.toNNReal / t)
        atTop (𝓝 (ContactTransition.contactSlope F gamma a beta (middleSlope F cost eta - 2))) := by
  intro ho p
  have hA23 := area23_eq_of_auxLevel h hc h23
  have hgain := FourThresholdReward.gain_eq_of_calibration hF ho hQ hA23
  have hperf := FrozenFourThresholdControl.initialized_policy_gain
    hBF hBmeas hBcont hnull F x hF hx ho eta cost hc initial
  refine ⟨?_, ?_⟩
  · simpa only [TransverseContactControl.Performance, p, hgain] using hperf
  · have hr := FrozenFourThresholdControl.expectedExposure_tendsto_ellQ
      hBF hBmeas hBcont hnull F x hF hx ho cost hc
    rw [ellQ_eq_contactSlope h hc h23] at hr
    apply hr.congr
    intro t
    rw [expectedExposure_transfer]

/-- The actual optimal outer-pair policy retains its physical expected
leverage, count integrability, and expected-average gain after full-menu
embedding and arbitrary prescribed-label initialization. -/
theorem exists_outer_contact_performance
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (initial : Fin 3) :
    ∃ q : Policy (μ := μ) 𝓕 initial,
      TransverseContactControl.Performance S eta cost (outerGain F cost eta) hc q ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure q levels t.toNNReal / t)
        atTop (𝓝 (outerSlope F cost eta)) ∧
      (∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, q.process t outcome ≠ 1) := by
  have hA13 := area13_eq_of_outerGain h hc h13
  obtain ⟨p, hN, hlim, hgain⟩ := PairControl.exists_attaining_band
    hBF hBmeas hBcont hnull F x hF hx (ContactCoattainment.outerBand h hc hA13) (0 : Fin 2)
  have hrate := ControlPremiumRate.pair_exposure_rate hBF hBmeas hBcont hnull F x hF hx
    hc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3) h13 p hN hlim
  let q := ControlMenuMonotonicity.embedWithInitial p ContactCoattainment.outerEmbedding
    ContactCoattainment.outerEmbedding_injective initial
  have hl : levels ∘ ContactCoattainment.outerEmbedding = PairBandValue.levels 1 3 :=
    funext ContactCoattainment.outerEmbedding_level
  refine ⟨q, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun T => (ControlMenuMonotonicity.embedWithInitial_count_integrable_iff p
      ContactCoattainment.outerEmbedding ContactCoattainment.outerEmbedding_injective initial T).2
      (hN T)
  · apply PolicyInitializationGain.average_transfer_tendsto S levels (fun _ => 0)
      eta cost hc.le (PolicyEmbedding.embed p ContactCoattainment.outerEmbedding
        ContactCoattainment.outerEmbedding_injective) initial
    simpa only [PolicyEmbedding.finiteGain_embed, hl, Function.comp_def] using hlim
  · exact (ControlMenuMonotonicity.embedWithInitial_gain S (PairBandValue.levels 1 3)
      (fun _ => 0) levels (fun _ => 0) eta cost hc.le p ContactCoattainment.outerEmbedding
      ContactCoattainment.outerEmbedding_injective ContactCoattainment.outerEmbedding_level
      (fun _ => rfl) initial).trans hgain
  · apply hrate.congr
    intro t
    rw [expectedExposure_outer]
  · filter_upwards [ContactCoattainment.outer_process p initial] with outcome hp t
    exact (hp t).trans_ne (ContactCoattainment.outerEmbedding_ne_middle _)

/-- At contact, the same two actual optimizing policies have their respective
paper slopes as expected time-average leverages. A positive slope gap is not
needed for this contact identity itself. -/
theorem exists_two_optimizers_with_leverage
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (initial : Fin 3) :
    value S levels (fun _ => 0) eta cost hc.le 𝓕 initial = (outerGain F cost eta : EReal) ∧
    ∃ p q : Policy (μ := μ) 𝓕 initial,
      TransverseContactControl.Performance S eta cost (outerGain F cost eta) hc p ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure p levels t.toNNReal / t)
        atTop (𝓝 (ContactTransition.contactSlope F gamma a beta (middleSlope F cost eta - 2))) ∧
      TransverseContactControl.Performance S eta cost (outerGain F cost eta) hc q ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure q levels t.toNNReal / t)
        atTop (𝓝 (outerSlope F cost eta)) ∧
      (∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, q.process t outcome ≠ 1) := by
  have hv := (ContactCoattainment.coattainment hBF hBmeas hBcont hnull F x hF hx
    h hc hQ (area13_eq_of_outerGain h hc h13) (area23_eq_of_auxLevel h hc h23) h12.le initial).1
  have hp := four_contact_performance hBF hBmeas hBcont hnull F x hF hx h hc h23 hQ initial
  obtain ⟨q, hq, hmean, hout⟩ := exists_outer_contact_performance
    hBF hBmeas hBcont hnull F x hF hx h hc h13 initial
  exact ⟨hv, _, q, hp.1, hp.2, hq, hmean, hout⟩

/-- The two-policy mean-leverage conclusion on the original a.e.-continuous
Brownian basis, using its proved null-event repair. -/
theorem exists_two_optimizers_with_leverage_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (initial : Fin 3) :
    let S' := ActualCIRControl.solution hBF hcont hnull F x hF hx
    value S' levels (fun _ => 0) eta cost hc.le 𝓕 initial = (outerGain F cost eta : EReal) ∧
    ∃ p q : Policy (μ := μ) 𝓕 initial,
      TransverseContactControl.Performance S' eta cost (outerGain F cost eta) hc p ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure p levels t.toNNReal / t)
        atTop (𝓝 (ContactTransition.contactSlope F gamma a beta (middleSlope F cost eta - 2))) ∧
      TransverseContactControl.Performance S' eta cost (outerGain F cost eta) hc q ∧
      Tendsto (fun t : ℝ => ControlPremiumRate.expectedExposure q levels t.toNNReal / t)
        atTop (𝓝 (outerSlope F cost eta)) ∧
      (∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, q.process t outcome ≠ 1) :=
  exists_two_optimizers_with_leverage (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hc h13 h23 hQ h12 initial

end ActualControl
end ItoPort.ContactPolicyLeverage
