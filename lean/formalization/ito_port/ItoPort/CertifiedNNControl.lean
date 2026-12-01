import ItoPort.CertifiedNNTransition
import ItoPort.CompatibleAdjacentUpper

/-!
# Actual control improvement after an ordered NN contact

Equal actual adjacent areas first imply the two endpoint signs required by
adjacent-only verification. A positive actual NN residual then exhibits an
actual frozen four-threshold policy whose gain strictly exceeds the entire
adjacent-policy class. No optimality or gain premise is imposed on that
four-threshold policy. Numerical cost-tube verification is separate.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CertifiedNNControl
open Switching CompatibleAreas CompatibleBiasStrip CertifiedNNTransition
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {F eta cost : ℝ}

/-- Equal neighboring areas force the endpoint signs needed for the
restricted stochastic certificate, even when the direct outer jump fails. -/
theorem endpoint_signs (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost) :
    0 ≤ coupling F eta (gain F eta cost) (auxiliary F eta cost)
      (gamma F eta cost) (a F eta cost) (beta F eta cost) ∧
    0 ≤ area13 F eta (gain F eta cost) (a F eta cost) (b F eta cost) -
      coupling F eta (gain F eta cost) (auxiliary F eta cost)
        (gamma F eta cost) (a F eta cost) (beta F eta cost) := by
  have h1 := d1_at_u h
  have h3 := d3_at_zeta h
  rw [area12_eq hc h12 h] at h1
  rw [area23_eq hc h23 h] at h3
  have h3u := d3_monotone_left h (show u F eta cost ∈ Iic (zeta F eta cost) from h.u_lt_zeta.le)
    (show zeta F eta cost ∈ Iic (zeta F eta cost) by simp only [mem_Iic, le_refl]) h.u_lt_zeta.le
  have h1z := d1_antitone_right h (show u F eta cost ∈ Ici (u F eta cost) by simp only [mem_Ici, le_refl])
    (show zeta F eta cost ∈ Ici (u F eta cost) from h.u_lt_zeta.le) h.u_lt_zeta.le
  have hru := (outerDifference_range h (u F eta cost)).2
  have hrz := (outerDifference_range h (zeta F eta cost)).1
  simp only [d1, d3] at h1 h3 h3u h1z
  unfold outerDifference at hru hrz
  constructor <;> linarith

section Control
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels

include hnull

/-- The supremum over all actual adjacent policies equals the adjacent
pair-value sum, without any direct outer switching inequality. -/
theorem adjacent_value_eq (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (initial : Fin 3) :
    CompatibleAdjacentUpper.value S eta cost hc.le 𝓕 initial = (gain F eta cost : EReal) := by
  have hs := endpoint_signs hc h12 h23 h
  exact CompatibleAdjacentUpper.value_eq hBF hBmeas hBcont hnull F x hF hx
    h hs.1 hs.2 hc (area12_eq hc h12 h) (area23_eq hc h23 h) initial

/-- An actual frozen four-threshold policy has exactly the positive
residual excess, with integrable finite-horizon counts and an average limit. -/
theorem exists_improving_policy (hc : 0 < cost)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (hr : 0 < residual F eta cost) (initial : Fin 3) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S levels (fun _ => 0)
        eta cost hc.le p t.toNNReal / (t : EReal)) atTop
        (𝓝 ((gain F eta cost + residual F eta cost / A F eta cost : ℝ) : EReal)) ∧
      CIRSwitchingControl.gain S levels (fun _ => 0) eta cost hc.le p =
        ((gain F eta cost + residual F eta cost / A F eta cost : ℝ) : EReal) ∧
      (gain F eta cost : EReal) < CIRSwitchingControl.gain S levels (fun _ => 0) eta cost hc.le p := by
  let ho := FourThresholdReward.ordered_of_rootOrder h
  let p := PolicyInitializationGain.transfer
    (FrozenFourThresholdControl.actualPolicy hBF hBmeas hBcont hnull F x hF hx ho) initial
  have hh := FrozenFourThresholdControl.initialized_policy_gain hBF hBmeas hBcont hnull
    F x hF hx ho eta cost hc initial
  have he : BalancedPremium.gain levels (fun _ => 0) cost
      (FourThresholdOccupation.policy hF ho) eta =
      gain F eta cost + residual F eta cost / A F eta cost := by
    have he := four_gain_sub_eq hc h23 h
    linarith
  refine ⟨p, hh.1, ?_, ?_, ?_⟩
  · simpa only [he] using hh.2.1
  · simpa only [he] using hh.2.2
  · rw [show CIRSwitchingControl.gain S levels (fun _ => 0) eta cost hc.le p =
      ((gain F eta cost + residual F eta cost / A F eta cost : ℝ) : EReal) from
      by simpa only [he] using hh.2.2]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (div_pos hr (durations_pos h).2.2))

/-- Positive NN residual gives strict improvement in the full actual
policy class for every prescribed initial label. -/
theorem full_value_gt_of_residual_pos (hc : 0 < cost)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (hr : 0 < residual F eta cost) (initial : Fin 3) :
    (gain F eta cost : EReal) < CIRSwitchingControl.value S levels (fun _ => 0)
      eta cost hc.le 𝓕 initial := by
  obtain ⟨p, _, _, _, hp⟩ := exists_improving_policy hBF hBmeas hBcont hnull
    F x hF hx hc h23 h hr initial
  exact hp.trans_le (CIRSwitchingControl.gain_le_value S levels (fun _ => 0) eta cost hc.le p)

/-- The entire adjacent-policy supremum is strictly below the full value. -/
theorem value_lt_full_of_residual_pos (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (hr : 0 < residual F eta cost) (initial : Fin 3) :
    CompatibleAdjacentUpper.value S eta cost hc.le 𝓕 initial <
      CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initial := by
  rw [adjacent_value_eq hBF hBmeas hBcont hnull F x hF hx hc h12 h23 h initial]
  exact full_value_gt_of_residual_pos hBF hBmeas hBcont hnull F x hF hx hc h23 h hr initial

/-- Every actual adjacent policy, including one with infinite expected
counts, is strictly suboptimal when the residual is positive. -/
theorem gain_lt_full_of_residual_pos (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (hr : 0 < residual F eta cost) {initial : Fin 3}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (hp : CompatibleAdjacentUpper.Adjacent p) :
    CIRSwitchingControl.gain S levels (fun _ => 0) eta cost hc.le p <
      CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initial :=
  (CompatibleAdjacentUpper.gain_le_value S eta cost hc.le p hp).trans_lt
    (value_lt_full_of_residual_pos hBF hBmeas hBcont hnull F x hF hx hc h12 h23 h hr initial)

end Control

section ActualDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels

/-- The supplied a.e.-continuous Brownian driver and its original policy
filtration are retained in the actual restricted-value identification. -/
theorem adjacent_value_eq_ae_driver (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (initial : Fin 3) :
    CompatibleAdjacentUpper.value S eta cost hc.le 𝓕 initial = (gain F eta cost : EReal) :=
  adjacent_value_eq (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc h12 h23 h initial

theorem full_value_gt_of_residual_pos_ae_driver (hc : 0 < cost)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (hr : 0 < residual F eta cost) (initial : Fin 3) :
    (gain F eta cost : EReal) < CIRSwitchingControl.value S levels (fun _ => 0)
      eta cost hc.le 𝓕 initial :=
  full_value_gt_of_residual_pos (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc h23 h hr initial

theorem value_lt_full_of_residual_pos_ae_driver (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (hr : 0 < residual F eta cost) (initial : Fin 3) :
    CompatibleAdjacentUpper.value S eta cost hc.le 𝓕 initial <
      CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initial :=
  value_lt_full_of_residual_pos (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc h12 h23 h hr initial

theorem gain_lt_full_of_residual_pos_ae_driver (hc : 0 < cost)
    (h12 : PairPremiumRegularity.Active F cost 1 2 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta) (h : Ordered F eta cost)
    (hr : 0 < residual F eta cost) {initial : Fin 3}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (hp : CompatibleAdjacentUpper.Adjacent p) :
    CIRSwitchingControl.gain S levels (fun _ => 0) eta cost hc.le p <
      CIRSwitchingControl.value S levels (fun _ => 0) eta cost hc.le 𝓕 initial :=
  gain_lt_full_of_residual_pos (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc h12 h23 h hr p hp

end ActualDriver
end ItoPort.CertifiedNNControl
