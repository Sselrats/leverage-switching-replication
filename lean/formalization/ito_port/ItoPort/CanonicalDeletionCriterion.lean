import ItoPort.CanonicalDeletionVerification
import ItoPort.CanonicalMajorantExistence
import ItoPort.CanonicalMiddleRegularity

/-!
# Sufficient canonical deletion from the actual least middle candidate

The outer band and the lower switching obstacle are derived from the actual
canonical roots and the constructed scale envelope. The upper obstacle is
the genuine deletion test; it is not implied by the comparison D <= 0.
The stochastic wrappers consume the proved actual candidate regularity
and generator inequality, without assuming an Itô or value conclusion.

This module proves the sufficient direction, not the converse when the
upper obstacle fails.
-/

noncomputable section
namespace ItoPort.CanonicalDeletionCriterion
open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

variable {F eta cost r i j : ℝ}

/-- The literal canonical pair roots form the required verification band. -/
theorem canonicalBand (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ActivePairHuber.Band F eta cost r j (PairPremiumRegularity.value F cost r j eta)
      (PairPremiumRegularity.lower F cost r j eta)
      (PairPremiumRegularity.upper F cost r j eta) := by
  obtain ⟨ha, hap, hpb, hra, hrb, harea⟩ :=
    PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  exact ⟨hF, hactive.1, hc, hrj, by linarith, ha, hap, hpb, hra, hrb, harea⟩

/-- The manuscript's extended critical-cost condition implies actual outer
activity, including the high-premium infinite-critical-cost case. -/
theorem active_of_extended_cost_lt (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost)
    (hr : 0 ≤ r) (hrj : r < j)
    (hlt : ENNReal.ofReal cost < HighPremiumPair.extendedGammaCost F eta r j) :
    PairPremiumRegularity.Active F cost r j eta := by
  by_cases hm : eta < (r+j)/2
  · rw [HighPremiumPair.extendedGammaCost_eq_ofReal hF heta hrj hm,
      ENNReal.ofReal_lt_ofReal_iff (PairMeasureThreshold.gammaCost_pos hF heta hrj hm)] at hlt
    exact PairPremiumRegularity.active_of_low_premium hF hc heta hrj hm hlt
  · exact PairPremiumRegularity.active_of_high_premium hF hc heta hr hrj (le_of_not_gt hm)

/-- The state-space formula for the canonical middle candidate dominates
the literal lower obstacle; this is a consequence of least-envelope existence. -/
theorem lower_obstacle (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    {y : ℝ} (hy : 0 < y) :
    max (CanonicalObstacleShape.lower F eta cost r j y)
      (CanonicalObstacleShape.upper F eta cost r j y) - cost ≤
      CanonicalObstacleShape.particular F eta (PairPremiumRegularity.value F cost r j eta) i y +
        CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F y) := by
  have h := CanonicalMajorantExistence.le_majorant hF hc hr hri hij hactive hD
    (ContactArea.E F y)
  simp only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hy,
    CanonicalObstacleShape.transformed, CanonicalObstacleShape.obstacle] at h
  linarith

/-- The actual canonical upper switching-obstacle test on the positive
state space. The envelope already contains the single lower-obstacle cost. -/
def UpperObstacle (hF : 1 < F) (eta cost r i j : ℝ) : Prop :=
  ∀ y, 0 < y →
    CanonicalObstacleShape.particular F eta (PairPremiumRegularity.value F cost r j eta) i y +
      CanonicalMajorantExistence.majorant hF eta cost r i j (ContactArea.E F y) ≤
        min (CanonicalObstacleShape.lower F eta cost r j y)
          (CanonicalObstacleShape.upper F eta cost r j y) + cost

/-- The regularity witness and generator inequality for verification are
constructed from parameters, rather than retained as final premises. -/
theorem exists_middleRegularity (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ R : CanonicalDeletionVerification.MiddleRegularity F
        (CanonicalMiddleRegularity.middle hF eta cost r i j),
      ∀ y, 0 < y → y ∉ R.knots →
        GeneratorIdentity.generator F (CanonicalMiddleRegularity.middle hF eta cost r i j) y +
          GeneratorIdentity.reward eta i y ≤ PairPremiumRegularity.value F cost r j eta := by
  obtain ⟨C⟩ := CanonicalMiddleRegularity.exists_regularity hF hc hr hri hij hactive hD
  exact ⟨{
    knots := C.knots
    measurable := C.measurable
    first := C.first
    second := C.second
    slopeConstant := C.slopeConstant
    slope_nonneg := C.slope_nonneg
    slope_bound := C.slope_bound
    generatorConstant := C.generatorConstant
    generator_nonneg := C.generator_nonneg
    generator_bound := C.generator_bound
  }, C.generator_le⟩

theorem middle_lower_obstacle (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    {y : ℝ} (hy : 0 < y) :
    max (CanonicalObstacleShape.lower F eta cost r j y)
      (CanonicalObstacleShape.upper F eta cost r j y) - cost ≤
        CanonicalMiddleRegularity.middle hF eta cost r i j y := by
  simpa only [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy,
    CanonicalMiddleRegularity.lift] using lower_obstacle hF hc hr hri hij hactive hD hy

/-- The positive-state test is independent of the arbitrary measurable
extension of the middle candidate to nonpositive states. -/
theorem upperObstacle_iff_middle (hF : 1 < F) :
    UpperObstacle hF eta cost r i j ↔
      ∀ y, 0 < y → CanonicalMiddleRegularity.middle hF eta cost r i j y ≤
        min (CanonicalObstacleShape.lower F eta cost r j y)
          (CanonicalObstacleShape.upper F eta cost r j y) + cost := by
  constructor <;> intro h y hy
  · simpa only [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy,
      CanonicalMiddleRegularity.lift] using h y hy
  · simpa only [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy,
      CanonicalMiddleRegularity.lift] using h y hy

/-- Failure of the test gives an actual strict violation at a positive
state; no improvement or converse verification is asserted here. -/
theorem not_upperObstacle_iff_middle (hF : 1 < F) :
    ¬ UpperObstacle hF eta cost r i j ↔
      ∃ y, 0 < y ∧
        min (CanonicalObstacleShape.lower F eta cost r j y)
          (CanonicalObstacleShape.upper F eta cost r j y) + cost <
            CanonicalMiddleRegularity.middle hF eta cost r i j y := by
  classical
  rw [upperObstacle_iff_middle]
  simp only [not_forall, not_le, exists_prop]

section Control
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

include hnull in
/-- The canonical active outer value is the actual stochastic two-label
value, for either prescribed initial label. -/
theorem outer_value_eq (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (initial : Fin 2) :
    CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
      eta cost hc.le 𝓕 initial = (PairPremiumRegularity.value F cost r j eta : EReal) :=
  PairControl.value_eq_of_band hBF hBmeas hBcont hnull F x hF hx
    (canonicalBand hF hc hr hrj hactive) initial

include hnull in
/-- Parameter-only sufficient canonical deletion. The only remaining
candidate test is the actual upper switching obstacle. -/
theorem value_eq_of_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hupper : UpperObstacle hF eta cost r i j) (initial : Fin 3) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial = (PairPremiumRegularity.value F cost r j eta : EReal) := by
  obtain ⟨R, hgen⟩ := exists_middleRegularity hF hc hr hri hij hactive hD
  apply CanonicalDeletionVerification.value_eq_of_middle hBF hBmeas hBcont hnull F x hF hx
    (canonicalBand hF hc hr (hri.trans hij) hactive) R hgen
  · intro y hy
    exact middle_lower_obstacle hF hc hr hri hij hactive hD hy
  · exact (upperObstacle_iff_middle hF).mp hupper

include hnull in
/-- Deleting the middle label preserves the actual full-policy value,
independently of the prescribed initial label in either menu. -/
theorem value_eq_outer_of_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hupper : UpperObstacle hF eta cost r i j) (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value S (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0)
      eta cost hc.le 𝓕 initial =
    CIRSwitchingControl.value S (PairBandValue.levels r j) (fun _ => 0)
      eta cost hc.le 𝓕 outerInitial := by
  rw [value_eq_of_upperObstacle hBF hBmeas hBcont hnull F x hF hx hc hr hri hij hactive hD hupper,
    outer_value_eq hBF hBmeas hBcont hnull F x hF hx hc hr (hri.trans hij) hactive]

end Control

section AlmostEverywhereDriver
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

/-- The same outer-pair identification for an a.e.-continuous driver,
using the actual filtration-preserving construction. -/
theorem actual_outer_value_eq (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (initial : Fin 2) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 initial =
        (PairPremiumRegularity.value F cost r j eta : EReal) :=
  outer_value_eq (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc hr hrj hactive initial

/-- The sufficient canonical deletion theorem on the original filtered
Brownian basis, assuming only a.e. continuity of its driver. -/
theorem actual_value_eq_of_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hupper : UpperObstacle hF eta cost r i j) (initial : Fin 3) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0) eta cost hc.le 𝓕 initial =
        (PairPremiumRegularity.value F cost r j eta : EReal) :=
  value_eq_of_upperObstacle (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc hr hri hij hactive hD hupper initial

/-- Actual menu deletion with arbitrary prescribed initial labels,
on the public a.e.-continuous-driver construction. -/
theorem actual_value_eq_outer_of_upperObstacle (hc : 0 < cost) (hr : 0 ≤ r)
    (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    (hupper : UpperObstacle hF eta cost r i j) (initial : Fin 3) (outerInitial : Fin 2) :
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      (ControlMenuMonotonicity.tripleLevels r i j) (fun _ => 0) eta cost hc.le 𝓕 initial =
    CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
      (PairBandValue.levels r j) (fun _ => 0) eta cost hc.le 𝓕 outerInitial :=
  value_eq_outer_of_upperObstacle (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull F x hF hx hc hr hri hij hactive hD hupper initial outerInitial

end AlmostEverywhereDriver

end ItoPort.CanonicalDeletionCriterion
