import ItoPort.CompatibleStochasticCertificate
import ItoPort.FourThresholdCalibration
import ItoPort.CalibratedPolicyGain
import ItoPort.PolicyInitializationGain

/-!
# Actual four-threshold CIR control

The compatible biases supply genuine finite-index expected Itô identities.
The concrete policy's holding and switching calibration then determines its
expected counts and long-run gain. Finite initialization changes the prescribed
initial label without changing the limiting objective.
-/

noncomputable section
namespace ItoPort.FourThresholdControl

open Switching CompatibleAreas CompatibleBias CompatibleBiasRegularity
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost g k gamma a u zeta b beta : ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "U" => bias F eta cost g k gamma a b beta
local notation "D" => CompatibleStochasticCertificate.knots gamma a b beta
local notation "L" => fun i => CIRBiasIto.generator F (U i) D

include hnull

/-- Actual CIR and compatible-bias regularity prove the finite-index
expected identity for every admissible policy, without count integrability
or any stochastic calibration assumption. -/
theorem finite_expected_identity
    (h : RootOrder F eta g k gamma a u zeta b beta) {initial : Fin 3}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) (m : ℕ) :
    (∫ outcome, U (SwitchingLabel.truncatedProcess p.times p.labels m T outcome)
      ((S).process T outcome) ∂μ) - U initial x =
      (∫ outcome, CalibratedSwitchingLimit.timeIntegral L
        (SwitchingLabel.truncatedProcess p.times p.labels m) (S).process T outcome ∂μ) +
      ∫ outcome, SwitchingTelescoping.truncatedJumpSum p.times p.labels (S).process U m T outcome ∂μ := by
  obtain ⟨R⟩ := CompatibleStochasticCertificate.bias_regularity h cost
  have hrate : ∀ T i, (fun z : ℝ≥0 × Ω => CIRSwitchingIto.rate R i ((S).process z.1 z.2))
      =ᵐ[(timeMeasure_T T).prod μ]
        fun z => CIRBiasIto.generator F (U i) D ((S).process z.1 z.2) := by
    intro T i
    exact (CIRSwitchingIto.rate_ae_eq hBF hBmeas hBcont F x hF hx R T i).trans
      (CIRBiasIto.generator_ae_eq hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
        (f := U i) D T).symm
  have he := (CIRSwitchingIto.finiteIdentity_of_ae_eq hBF hBmeas hBcont hnull
    F x hF hx R p L hrate).identity T m
  have hinitial : (∫ outcome, U (p.labels 0 outcome)
      (CIRUnclippedPath.process hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx 0 outcome) ∂μ) =
      U initial x := by
    simp [p.initial_label, CIRUnclippedPath.process_zero]
  simpa only [CIRConstructedProcess.construct, hinitial] using he


/-- The four-threshold policy with at most one extra intervention at time
zero to honor any prescribed initial label. -/
def initializedPolicy (h : RootOrder F eta g k gamma a u zeta b beta) (initial : Fin 3) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 initial :=
  PolicyInitializationGain.transfer
    (FourThresholdCalibration.actualPolicy hBF hBmeas hBcont hnull F x hF hx h) initial

/-- Actual holding and contact geometry, together with the proved finite
Itô identities, imply finite expected counts and the calibrated gain. -/
theorem policy_gain
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    let p := FourThresholdCalibration.actualPolicy hBF hBmeas hBcont hnull F x hF hx h
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le p = (g : EReal) := by
  intro p
  obtain ⟨K, hK, hbound⟩ := CompatibleStochasticCertificate.uniform_bounds h cost
  exact CalibratedPolicyGain.gain_eq_of_finite_ito (S) p U L
    (fun i => (bias_C1 h cost i).continuous.measurable)
    (fun i y _ => (bias_C1 h cost i).differentiable one_ne_zero y)
    (fun i => ⟨K, hK, fun y hy => (hbound i y hy.le).1⟩)
    (FourThresholdCalibration.rate_measurable F eta cost g k gamma a b beta)
    (fun i y hy => FourThresholdCalibration.rate_bound h cost i hy)
    CompatibleMeasureCertificate.levels (fun _ => 0) eta g cost hc
    (FourThresholdCalibration.jump hBF hBmeas hBcont hnull F x hF hx h hQ h23)
    (finite_expected_identity hBF hBmeas hBcont hnull F x hF hx h p)
    (FourThresholdCalibration.holding hBF hBmeas hBcont hnull F x hF hx h cost)

/-- Finite time-zero initialization preserves expected-count finiteness,
the expected-average limit, and the actual liminf gain. -/
theorem initialized_policy_gain
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    let p := initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le p = (g : EReal) := by
  let p := FourThresholdCalibration.actualPolicy hBF hBmeas hBcont hnull F x hF hx h
  obtain ⟨hcount, hlim, hgain⟩ := policy_gain hBF hBmeas hBcont hnull F x hF hx h hc hQ h23
  refine ⟨fun T => (PolicyInitializationGain.transfer_count_integrable_iff p initial T).2
      (hcount T), ?_, ?_⟩
  · exact PolicyInitializationGain.average_transfer_tendsto (S)
      CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc.le p initial hlim
  · exact (PolicyInitializationGain.gain_transfer (S) CompatibleMeasureCertificate.levels
      (fun _ => 0) eta cost hc.le p initial).trans hgain

/-- Under the four deterministic certificate bounds and two contact-area
equalities, the full actual stochastic-control value is exactly `g`. -/
theorem value_eq
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le 𝓕 initial = (g : EReal) := by
  apply le_antisymm
    (CompatibleStochasticCertificate.value_le hBF hBmeas hBcont hnull F x hF hx h hf hc initial)
  have hg := (initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx h hc hQ h23 initial).2.2
  rw [← hg]
  exact CIRSwitchingControl.gain_le_value (S) CompatibleMeasureCertificate.levels
    (fun _ => 0) eta cost hc.le _

/-- Actual attainment from every initial mode, with the entire admissible
policy class retained in the supremum. All stochastic obligations are outputs. -/
theorem value_eq_and_attainment
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le 𝓕 initial = (g : EReal) ∧
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le p =
          CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
            eta cost hc.le 𝓕 initial := by
  have hv := value_eq hBF hBmeas hBcont hnull F x hF hx h hf hc hQ h23 initial
  obtain ⟨hcount, hlim, hgain⟩ :=
    initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx h hc hQ h23 initial
  exact ⟨hv, initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial,
    hcount, hlim, hgain.trans hv.symm⟩

/-- The same conclusion on the manuscript's a.e.-continuous Brownian
basis, using the proved null-event repair in the supplied filtration. -/
theorem value_eq_and_attainment_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    let S' := ActualCIRControl.solution hBF hcont hnull F x hF hx
    CIRSwitchingControl.value S' CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le 𝓕 initial = (g : EReal) ∧
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S' CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S' CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le p =
          CIRSwitchingControl.value S' CompatibleMeasureCertificate.levels (fun _ => 0)
            eta cost hc.le 𝓕 initial :=
  value_eq_and_attainment (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hf hc hQ h23 initial

end ItoPort.FourThresholdControl
