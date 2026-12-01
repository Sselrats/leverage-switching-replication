import ItoPort.NormalizedFourThresholdChecker

/-!
# Actual stochastic control from a general-shape normalized finite certificate

This is a producer: only a checked scalar certificate and the usual actual
Brownian/CIR parameters are supplied. The full value, an attaining admissible
policy, finite expected counts, and the expected long-run gain are conclusions.
The driver may have merely almost-everywhere continuous paths.
-/
noncomputable section
namespace ItoPort.NormalizedFourThresholdControl
open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open NormalizedFourThresholdChecker
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  {F eta cLo cHi cost : ℝ} {N : ℕ}
  (C : Certificate F eta N cLo cHi) (hc : cost ∈ Icc cLo cHi)
  (hB : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hB hcont hnull F x C.parameter hx

/-- Every initial mode admits an actual attaining policy, with all stochastic
integrability and limiting assertions discharged by the constructed bias. -/
theorem value_eq_and_attainment (initial : Fin 3) :
    ∃ z ∈ Ioo C.zLo C.zHi, Calibration F eta cost z ∧
      CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost (C.cost_pos.trans_le hc.1).le 𝓕 initial = (NormalizedPairArea.gain F eta 1 z : EReal) ∧
      ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
        (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
        Tendsto (fun t : ℝ =>
          CIRSwitchingControl.finiteGain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
            eta cost (C.cost_pos.trans_le hc.1).le p t.toNNReal / (t : EReal)) atTop
          (𝓝 (NormalizedPairArea.gain F eta 1 z : EReal)) ∧
        CIRSwitchingControl.gain (S) CompatibleMeasureCertificate.levels (fun _ => 0)
          eta cost (C.cost_pos.trans_le hc.1).le p =
          CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
            eta cost (C.cost_pos.trans_le hc.1).le 𝓕 initial := by
  obtain ⟨z,hz,H⟩ := C.calibrated hc
  refine ⟨z,hz,H,?_⟩
  exact FourThresholdControl.value_eq_and_attainment_ae_driver hB hnull F x C.parameter hx
    hcont H.ordered H.fourBounds (C.cost_pos.trans_le hc.1) H.coupling H.area23 initial

/-- The actual full value is strictly enclosed by the checked normalized gain box. -/
theorem value_bounds (initial : Fin 3) :
    CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost (C.cost_pos.trans_le hc.1).le 𝓕 initial ∈
      Ioo (NormalizedPairArea.gain F eta 1 C.zLo : EReal)
        (NormalizedPairArea.gain F eta 1 C.zHi : EReal) := by
  obtain ⟨z,hz,_,hv,_⟩ := value_eq_and_attainment C hc hB hcont hnull x hx initial
  rw [hv]
  constructor
  · exact_mod_cast gain_strictMono C.parameter eta 1 hz.1
  · exact_mod_cast gain_strictMono C.parameter eta 1 hz.2

/-- Improvement over the actual adjacent gain is an output of the certificate. -/
theorem adjacent_gain_lt_value (initial : Fin 3) :
    (CertifiedNNTransition.gain F eta cost : EReal) <
      CIRSwitchingControl.value (S) CompatibleMeasureCertificate.levels (fun _ => 0)
        eta cost (C.cost_pos.trans_le hc.1).le 𝓕 initial := by
  obtain ⟨z,_,H,hv,_⟩ := value_eq_and_attainment C hc hB hcont hnull x hx initial
  rw [hv]
  exact_mod_cast H.adjacent_lt

end ItoPort.NormalizedFourThresholdControl
