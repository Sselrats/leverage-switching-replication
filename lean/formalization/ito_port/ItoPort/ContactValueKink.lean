import ItoPort.TransverseContactRegret

/-!
# Literal one-sided derivatives of the actual contact value

Actual full-menu values agree with the constructed outer and contact branches
on the respective punctured sides, and actual coattainment fixes the value at
the contact itself. These finite-value identities transfer the literal
difference-quotient limits. A strictly positive slope gap then rules out an
ordinary derivative of the actual stochastic value.
-/
noncomputable section
namespace ItoPort.ContactValueKink
open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open ContactBranches CIRSwitchingControl
open scoped NNReal ENNReal Topology

section Value
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ}

/-- Real-valued extraction of the actual full three-label supremum. Finiteness
at and near the contact is proved by the exact value identities below. -/
def realValue (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (cost : ℝ) (hc : 0 < cost) (𝓕 : Filtration ℝ≥0 mΩ) (initial : Fin 3)
    (premium : ℝ) : ℝ :=
  (value S CompatibleMeasureCertificate.levels (fun _ => 0)
    premium cost hc.le 𝓕 initial).toReal
end Value

section ContinuousDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost gamma a u zeta b beta : ℝ}
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

include hnull

/-- The literal left and right difference quotients of the actual full-menu
value converge to the two distinct paper leverage slopes. No branch-value or
smoothness conclusion is assumed: both are supplied by the actual contact
construction. -/
theorem actual_one_sided_derivatives
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) (initial : Fin 3) :
    realValue S cost hc 𝓕 initial eta = outerGain F cost eta ∧
    Tendsto (fun e => (realValue S cost hc 𝓕 initial e -
      realValue S cost hc 𝓕 initial eta) / (e - eta)) (𝓝[<] eta)
      (𝓝 (outerSlope F cost eta)) ∧
    Tendsto (fun e => (realValue S cost hc 𝓕 initial e -
      realValue S cost hc 𝓕 initial eta) / (e - eta)) (𝓝[>] eta)
      (𝓝 (FourThresholdLeverage.ellQ F gamma a zeta beta)) ∧
    ¬ DifferentiableAt ℝ (realValue S cost hc 𝓕 initial) eta := by
  obtain ⟨C, hdC, hleft, hright⟩ := TransverseContactControl.exists_two_sided_control
    hBF hBmeas hBcont hnull F x hF hx h hc h13 h23 hQ h12 hgap
  have hcontact := (ContactCoattainment.coattainment hBF hBmeas hBcont hnull F x hF hx h hc hQ
    (ContactBranches.area13_eq_of_outerGain h hc h13)
    (ContactBranches.area23_eq_of_auxLevel h hc h23) h12.le initial).1
  have hv : realValue S cost hc 𝓕 initial eta = outerGain F cost eta := by
    simp only [realValue, hcontact, EReal.toReal_coe]
  have hL : Tendsto (fun e => (realValue S cost hc 𝓕 initial e -
      realValue S cost hc 𝓕 initial eta) / (e - eta)) (𝓝[<] eta)
        (𝓝 (outerSlope F cost eta)) := by
    have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp
      (outerGain_hasDerivAt hF hc h13)).1
    apply hd.congr'
    filter_upwards [hleft] with e he
    rw [slope_def_field, hv]
    unfold realValue
    rw [he.1 initial, EReal.toReal_coe]
  have hR : Tendsto (fun e => (realValue S cost hc 𝓕 initial e -
      realValue S cost hc 𝓕 initial eta) / (e - eta)) (𝓝[>] eta)
        (𝓝 (FourThresholdLeverage.ellQ F gamma a zeta beta)) := by
    rw [← TransverseContactRegret.contactSlope_eq_ellQ h hc h23]
    have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp hdC).2
    apply hd.congr'
    filter_upwards [hright] with e he
    rw [slope_def_field, C.gain_self, hv]
    unfold realValue
    rw [he.1 initial, EReal.toReal_coe]
  refine ⟨hv, hL, hR, ?_⟩
  intro hd
  obtain ⟨hdL, hdR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  have hslope : slope (realValue S cost hc 𝓕 initial) eta =
      (fun e => (realValue S cost hc 𝓕 initial e -
        realValue S cost hc 𝓕 initial eta) / (e - eta)) := by
    funext e
    rw [slope_def_field]
  rw [hslope] at hdL hdR
  have heL := tendsto_nhds_unique hdL hL
  have heR := tendsto_nhds_unique hdR hR
  have he : outerSlope F cost eta = FourThresholdLeverage.ellQ F gamma a zeta beta :=
    heL.symm.trans heR
  rw [TransverseContactRegret.contactSlope_eq_ellQ h hc h23] at hgap
  exact hgap.ne he

end ContinuousDriver

section AEContinuousDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost gamma a u zeta b beta : ℝ}
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Final actual-value kink on the supplied filtration with only a.e. Brownian
path continuity; the state is the canonical positive CIR on its proved repair. -/
theorem actual_one_sided_derivatives_ae
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) (initial : Fin 3) :
    realValue S cost hc 𝓕 initial eta = outerGain F cost eta ∧
    Tendsto (fun e => (realValue S cost hc 𝓕 initial e -
      realValue S cost hc 𝓕 initial eta) / (e - eta)) (𝓝[<] eta)
      (𝓝 (outerSlope F cost eta)) ∧
    Tendsto (fun e => (realValue S cost hc 𝓕 initial e -
      realValue S cost hc 𝓕 initial eta) / (e - eta)) (𝓝[>] eta)
      (𝓝 (FourThresholdLeverage.ellQ F gamma a zeta beta)) ∧
    ¬ DifferentiableAt ℝ (realValue S cost hc 𝓕 initial) eta :=
  actual_one_sided_derivatives (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hc h13 h23 hQ h12 hgap initial

end AEContinuousDriver
end ItoPort.ContactValueKink
