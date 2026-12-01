import ItoPort.ContactTransition
import ItoPort.ContactCoattainment

/-!
# Actual stochastic control on both sides of a transverse contact

The hypotheses are the analytic base contact and its strictly positive slope
gap. Actual root charts and their four verification bounds are constructed by
`ContactTransition`; they are not supplied as desired optimality assumptions.
The left witness is the embedded outer-pair policy, and the right witness is
the initialized four-threshold policy. Expected count finiteness and limiting
gain are conclusions. All suprema retain the full admissible policy class.
-/

noncomputable section
namespace ItoPort.TransverseContactControl

open Switching CompatibleAreas MeasureTheory ProbabilityTheory Filter Set
open CIRSwitchingControl ContactBranches
open scoped NNReal ENNReal Topology

section Outputs
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBm : ∀ t, Measurable (B t)} {F x : ℝ}

/-- The concrete probabilistic conclusions for a policy, including genuine
integrability of every finite-horizon count. -/
def Performance (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)
    {𝓕 : Filtration ℝ≥0 mΩ} {initial : Fin 3}
    (eta cost g : ℝ) (hc : 0 < cost) (p : Policy (μ := μ) 𝓕 initial) : Prop :=
  (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
    Tendsto (fun t : ℝ => finiteGain S CompatibleMeasureCertificate.levels (fun _ => 0)
      eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
    gain S CompatibleMeasureCertificate.levels (fun _ => 0) eta cost hc.le p = (g : EReal)

/-- Zero deletion loss, together with an actual outer-only attaining policy
from every prescribed initial label. -/
def OuterRegion (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)
    (𝓕 : Filtration ℝ≥0 mΩ) (eta cost g : ℝ) (hc : 0 < cost) : Prop :=
  (∀ initial : Fin 3, value S CompatibleMeasureCertificate.levels (fun _ => 0)
    eta cost hc.le 𝓕 initial = (g : EReal)) ∧
  (∀ initial : Fin 2, value S (PairBandValue.levels 1 3) (fun _ => 0)
    eta cost hc.le 𝓕 initial = (g : EReal)) ∧
  ∀ initial : Fin 3, ∃ p : Policy (μ := μ) 𝓕 initial,
    Performance S eta cost g hc p ∧ (∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, p.process t outcome ≠ 1)

/-- Positive deletion loss and an actual attaining policy. The construction
below chooses the initialized four-threshold policy as its witness. -/
def FourRegion (S : CIRConstructedProcess.Solution (μ := μ) hBm F x)
    (𝓕 : Filtration ℝ≥0 mΩ) (eta cost g : ℝ) (hc : 0 < cost) : Prop :=
  (∀ initial : Fin 3, value S CompatibleMeasureCertificate.levels (fun _ => 0)
    eta cost hc.le 𝓕 initial = (g : EReal)) ∧
  (∀ initial : Fin 2, value S (PairBandValue.levels 1 3) (fun _ => 0)
    eta cost hc.le 𝓕 initial < (g : EReal)) ∧
  ∀ initial : Fin 3, ∃ p : Policy (μ := μ) 𝓕 initial, Performance S eta cost g hc p

end Outputs

section ActualControl
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost g k gamma a u zeta b beta : ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "levels" => CompatibleMeasureCertificate.levels

include hnull

/-- A genuine outer band and the deterministic verification strip imply
actual zero deletion loss. No stochastic performance is assumed. -/
theorem outer_region_of_certificate
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (h13 : area13 F eta g a b = 2 * cost) :
    OuterRegion S 𝓕 eta cost g hc := by
  refine ⟨?_, ?_, ?_⟩
  · intro initial
    obtain ⟨p, _, _, hp, _⟩ := ContactCoattainment.exists_outer_policy
      hBF hBmeas hBcont hnull F x hF hx h hc h13 initial
    apply le_antisymm
      (CompatibleStochasticCertificate.value_le hBF hBmeas hBcont hnull F x hF hx h hf hc initial)
    rw [← hp]
    exact gain_le_value S levels (fun _ => 0) eta cost hc.le p
  · intro initial
    exact PairControl.value_eq_of_band hBF hBmeas hBcont hnull F x hF hx
      (ContactCoattainment.outerBand h hc h13) initial
  · intro initial
    obtain ⟨p, hN, hlim, hgain, hout⟩ := ContactCoattainment.exists_outer_policy
      hBF hBmeas hBcont hnull F x hF hx h hc h13 initial
    exact ⟨p, ⟨hN, hlim, hgain⟩, hout⟩

/-- The four-threshold certificate gives actual optimality, and a strict
analytic outer-value comparison becomes a strict stochastic comparison. -/
theorem four_region_of_certificate
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hf : FourBounds F eta cost g k gamma a u zeta b beta) (hc : 0 < cost)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (hstrict : outerGain F cost eta < g) :
    FourRegion S 𝓕 eta cost g hc := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun initial => FourThresholdControl.value_eq
      hBF hBmeas hBcont hnull F x hF hx h hf hc hQ h23 initial
  · intro initial
    rw [PairControl.value_eq_measure hBF hBmeas hBcont hnull F x hF hx
      h.premium (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3) hc initial]
    exact EReal.coe_lt_coe_iff.mpr hstrict
  · intro initial
    exact ⟨FourThresholdControl.initializedPolicy hBF hBmeas hBcont hnull F x hF hx h initial,
      FourThresholdControl.initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx
        h hc hQ h23 initial⟩

/-- The paper's base contact and transverse slope condition construct an
actual left zero-loss region and a right positive-loss region. Both include
attaining policies and genuine finite expected counts for every initial label.
The implicit gain branch has the contact slope calculated from the integral. -/
theorem exists_two_sided_control
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) :
    ∃ C : Branches F cost eta gamma a u zeta b beta,
      HasDerivAt C.gain
        (ContactTransition.contactSlope F gamma a beta (middleSlope F cost eta - 2)) eta ∧
      (∀ᶠ e in 𝓝[<] eta, OuterRegion S 𝓕 e cost (outerGain F cost e) hc) ∧
      (∀ᶠ e in 𝓝[>] eta, FourRegion S 𝓕 e cost (C.gain e) hc) := by
  obtain ⟨C, hleft, hright⟩ := ContactTransition.exists_two_sided_certificate
    h hc h13 h23 hQ h12 hgap
  refine ⟨C, ?_, ?_, ?_⟩
  · exact ContactTransition.implicit_gain_hasDerivAt C.chart h C.gain_self rfl
      (C.gain_smooth.differentiableAt (by simp)) (auxLevel_hasDerivAt hF hc h23)
      (C.gain_spec.mono fun _ hh => hh.1)
  · filter_upwards [hleft, C.aux_spec.filter_mono nhdsWithin_le_nhds,
      (C.aux_area13_eventually hF hc h13).filter_mono nhdsWithin_le_nhds] with e he hs ha
    exact outer_region_of_certificate hBF hBmeas hBcont hnull F x hF hx hs.2 he.2 hc ha
  · filter_upwards [hright, C.gain_spec.filter_mono nhdsWithin_le_nhds,
      (C.gain_area23_eventually hF hc h23).filter_mono nhdsWithin_le_nhds] with e he hs ha
    exact four_region_of_certificate hBF hBmeas hBcont hnull F x hF hx
      hs.2 he.2 hc hs.1 ha he.1

/-- The same actual two-sided conclusion for an a.e.-continuous Brownian
input, using the proved common-null-event repair in its original filtration. -/
theorem exists_two_sided_control_ae_driver
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (h : RootOrder F eta (outerGain F cost eta) (auxLevel F cost eta)
      gamma a u zeta b beta)
    (hc : 0 < cost) (h13 : PairPremiumRegularity.Active F cost 1 3 eta)
    (h23 : PairPremiumRegularity.Active F cost 2 3 eta)
    (hQ : coupling F eta (outerGain F cost eta) (auxLevel F cost eta) gamma a beta = cost)
    (h12 : area12 F eta (outerGain F cost eta) (auxLevel F cost eta) u beta < 2 * cost)
    (hgap : outerSlope F cost eta < ContactTransition.contactSlope F gamma a beta
      (middleSlope F cost eta - 2)) :
    let S' := ActualCIRControl.solution hBF hcont hnull F x hF hx
    ∃ C : Branches F cost eta gamma a u zeta b beta,
      HasDerivAt C.gain
        (ContactTransition.contactSlope F gamma a beta (middleSlope F cost eta - 2)) eta ∧
      (∀ᶠ e in 𝓝[<] eta, OuterRegion S' 𝓕 e cost (outerGain F cost e) hc) ∧
      (∀ᶠ e in 𝓝[>] eta, FourRegion S' 𝓕 e cost (C.gain e) hc) :=
  exists_two_sided_control (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx h hc h13 h23 hQ h12 hgap

end ActualControl
end ItoPort.TransverseContactControl
