import ItoPort.FourThresholdControl
import ItoPort.CompatibleAdjacentCalibration
import ItoPort.CalibratedPolicyGain
import ItoPort.PolicyInitializationGain

/-!
# Actual compatible adjacent CIR control

The compatible adjacent policy permits overlapping bands in the order
`gamma < u < zeta < beta`. Actual holding and intervention calibration yield
its expected counts and long-run gain. A finite adjacent initialization walk
preserves both the objective and adjacency from every prescribed initial mode.
-/

noncomputable section
namespace ItoPort.CompatibleAdjacentControl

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
local notation "L" => FourThresholdCalibration.rate F eta cost g k gamma a b beta

include hnull

/-- The actual compatible adjacent policy with a finite adjacent walk at
time zero to honor any prescribed initial mode. -/
def initializedPolicy (h : RootOrder F eta g k gamma a u zeta b beta) (initial : Fin 3) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 initial :=
  PolicyInitialization.prepend
    (CompatibleAdjacentCalibration.actualPolicy hBF hBmeas hBcont hnull F x hF hx h)
    (PolicyInitialization.stepCount initial (CompatibleAdjacentPolicy.initialMode u x))
    (PolicyInitialization.walk initial (CompatibleAdjacentPolicy.initialMode u x))
    (PolicyInitialization.walk_zero _ _) (PolicyInitialization.walk_end _ _)
    (PolicyInitialization.walk_changes _ _)

/-- Actual holding and contact geometry, together with the proved finite
Itô identities, imply finite expected counts and the calibrated gain. -/
theorem policy_gain
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    let p := CompatibleAdjacentCalibration.actualPolicy hBF hBmeas hBcont hnull F x hF hx h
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
    (CompatibleAdjacentCalibration.jump hBF hBmeas hBcont hnull F x hF hx h h12 h23)
    (FourThresholdControl.finite_expected_identity hBF hBmeas hBcont hnull F x hF hx h p)
    (CompatibleAdjacentCalibration.holding hBF hBmeas hBcont hnull F x hF hx h cost)

/-- Finite time-zero initialization preserves expected-count finiteness,
the expected-average limit, and the actual liminf gain. -/
theorem initialized_policy_gain
    (h : RootOrder F eta g k gamma a u zeta b beta) (hc : 0 < cost)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    let p := initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost hc.le p = (g : EReal) := by
  let p := CompatibleAdjacentCalibration.actualPolicy hBF hBmeas hBcont hnull F x hF hx h
  let j := CompatibleAdjacentPolicy.initialMode u x
  let m := PolicyInitialization.stepCount initial j
  let v := PolicyInitialization.walk initial j
  have h0 : v 0 = initial := PolicyInitialization.walk_zero initial j
  have hm : v m = j := PolicyInitialization.walk_end initial j
  have hstep : ∀ n < m, v (n + 1) ≠ v n := PolicyInitialization.walk_changes initial j
  obtain ⟨hcount, hlim, hgain⟩ := policy_gain hBF hBmeas hBcont hnull F x hF hx h hc h12 h23
  refine ⟨fun T => (PolicyInitializationGain.prepend_count_integrable_iff p m v h0 hm hstep T).2
      (hcount T), ?_, ?_⟩
  · exact PolicyInitializationGain.average_prepend_tendsto (S)
      CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc.le p m v h0 hm hstep hlim
  · exact (PolicyInitializationGain.gain_prepend (S) CompatibleMeasureCertificate.levels
      (fun _ => 0) eta cost hc.le p m v h0 hm hstep).trans hgain

/-- Every finite intervention remains adjacent, including each charged
initialization step at time zero. -/
theorem initialized_policy_adjacent
    (h : RootOrder F eta g k gamma a u zeta b beta) (initial : Fin 3) :
    let q := initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial
    ∀ᵐ outcome ∂μ, ∀ n : ℕ, q.times (n + 1) outcome < ⊤ →
      (q.labels (n + 1) outcome).val = (q.labels n outcome).val + 1 ∨
        (q.labels n outcome).val = (q.labels (n + 1) outcome).val + 1 := by
  let p := CompatibleAdjacentCalibration.actualPolicy hBF hBmeas hBcont hnull F x hF hx h
  let j := CompatibleAdjacentPolicy.initialMode u x
  let m := PolicyInitialization.stepCount initial j
  let v := PolicyInitialization.walk initial j
  have h0 : v 0 = initial := PolicyInitialization.walk_zero initial j
  have hm : v m = j := PolicyInitialization.walk_end initial j
  have hstep : ∀ n < m, v (n + 1) ≠ v n := PolicyInitialization.walk_changes initial j
  have hw : ∀ n < m, (v (n + 1)).val = (v n).val + 1 ∨
      (v n).val = (v (n + 1)).val + 1 :=
    fun n hn => PolicyInitialization.walk_adjacent initial j hn
  have hp : ∀ᵐ outcome ∂μ, ∀ n : ℕ, p.times (n + 1) outcome < ⊤ →
      (p.labels (n + 1) outcome).val = (p.labels n outcome).val + 1 ∨
        (p.labels n outcome).val = (p.labels (n + 1) outcome).val + 1 :=
    CompatibleAdjacentPolicy.policy_adjacent gamma u zeta beta
      (h.gamma_lt_a.trans h.a_lt_u) h.u_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta)
      (S).process (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous x
  exact PolicyInitializationGain.prepend_adjacent p m v h0 hm hstep hw hp

/-- Under the four deterministic certificate bounds and two contact-area
equalities, the full actual stochastic-control value is exactly `g`. -/
theorem value_eq
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) (initial : Fin 3) :
    CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le 𝓕 initial = (g : EReal) := by
  apply le_antisymm
    (CompatibleStochasticCertificate.value_le hBF hBmeas hBcont hnull F x hF hx h hf hc initial)
  have hg := (initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx h hc h12 h23 initial).2.2
  rw [← hg]
  exact CIRSwitchingControl.gain_le_value (S) CompatibleMeasureCertificate.levels
    (fun _ => 0) eta cost hc.le _

/-- Actual attainment from every initial mode, with the entire admissible
policy class retained in the supremum. All stochastic obligations are outputs. -/
theorem value_eq_and_attainment
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (h12 : area12 F eta g k u beta = 2 * cost)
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
            eta cost hc.le 𝓕 initial ∧
      (∀ᵐ outcome ∂μ, ∀ n : ℕ, p.times (n + 1) outcome < ⊤ →
        (p.labels (n + 1) outcome).val = (p.labels n outcome).val + 1 ∨
          (p.labels n outcome).val = (p.labels (n + 1) outcome).val + 1) := by
  have hv := value_eq hBF hBmeas hBcont hnull F x hF hx h hf hc h12 h23 initial
  obtain ⟨hcount, hlim, hgain⟩ :=
    initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx h hc h12 h23 initial
  exact ⟨hv, initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial,
    hcount, hlim, hgain.trans hv.symm,
    initialized_policy_adjacent hBF hBmeas hBcont hnull F x hF hx h initial⟩

/-- The same conclusion on the manuscript's a.e.-continuous Brownian
basis, using the proved null-event repair in the supplied filtration. -/
theorem value_eq_and_attainment_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (h12 : area12 F eta g k u beta = 2 * cost)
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
            eta cost hc.le 𝓕 initial ∧
      (∀ᵐ outcome ∂μ, ∀ n : ℕ, p.times (n + 1) outcome < ⊤ →
        (p.labels (n + 1) outcome).val = (p.labels n outcome).val + 1 ∨
          (p.labels n outcome).val = (p.labels (n + 1) outcome).val + 1) :=
  value_eq_and_attainment (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hf hc h12 h23 initial

end ItoPort.CompatibleAdjacentControl
