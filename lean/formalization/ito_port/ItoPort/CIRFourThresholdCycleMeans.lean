import ItoPort.CIRTwoPointCycles
import ItoPort.FourThresholdCycleOccupations
import ItoPort.CIRFourThresholdRenewal

/-!
# Actual a-start four-threshold cycle duration and mode means

The raw cycle is the first beta hit followed by the first a return. The
existing actual independent-leg construction supplies its genuine finite
means; literal mode occupations are then identified pathwise. In particular,
the low occupation is the final downward passage and the middle occupation
is the first upward passage minus the previously derived high occupation.
-/

noncomputable section
namespace ItoPort.CIRFourThresholdCycleMeans
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open scoped NNReal Topology BoundedContinuousFunction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (beta : ℝ)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F a hF ha
local notation "z" => CIRTwoPointCycles.target a beta
local notation "times" => ThresholdHittingPolicy.times (CIRConstructedProcess.Solution.process S) z

def duration (ω : Ω) : ℝ :=
  StoppingTimeFiniteMean.realTime (FourThresholdCycleRotation.returnTime (S).process a beta) ω

def upperDuration (ω : Ω) : ℝ :=
  StoppingTimeFiniteMean.realTime (FourThresholdCycleRotation.upperTime (S).process beta) ω

def lowDuration (ω : Ω) : ℝ :=
  duration hBF hcont hnull F a hF ha beta ω - upperDuration hBF hcont hnull F a hF ha beta ω

theorem entry_zero : times 1 = fun _ => (0 : WithTop ℝ≥0) := by
  funext ω
  apply ThresholdHittingPolicy.times_one_eq_zero_of_initial
  simpa only [CIRTwoPointCycles.target, Nat.zero_mod, ite_true] using (S).initial ω

theorem upper_eq_times : FourThresholdCycleRotation.upperTime (S).process beta = times 2 := by
  change ThresholdHittingPolicy.hitAfterStopping (S).process {beta} (fun _ => (0 : ℝ≥0)) =
    ThresholdHittingPolicy.hitAfterStopping (S).process {z 1} (times 1)
  rw [entry_zero]
  rfl

theorem return_eq_times : FourThresholdCycleRotation.returnTime (S).process a beta = times 3 := by
  change ThresholdHittingPolicy.hitAfterStopping (S).process {a}
      (FourThresholdCycleRotation.upperTime (S).process beta) =
    ThresholdHittingPolicy.hitAfterStopping (S).process {z 2} (times 2)
  rw [upper_eq_times]
  rfl

theorem upper_eq_firstHit : FourThresholdCycleRotation.upperTime (S).process beta =
    ActualCIRHittingMean.firstHit hBF hcont hnull F a hF ha beta := by
  funext ω
  exact ThresholdHittingPolicy.hitAfterStopping_of_coe {beta} rfl

theorem cycle_length_eq (ω : Ω) :
    (CIRTwoPointCycles.cycles hBF hcont hnull F a hF ha a beta
      (0 : CIRFeller.State →ᵇ ℝ) 1 ω).1 = duration hBF hcont hnull F a hF ha beta ω := by
  rw [CIRTwoPointCycles.cycles_eq_marks]
  change (((times 3 ω).untopD 0 : ℝ≥0) : ℝ) - (((times 1 ω).untopD 0 : ℝ≥0) : ℝ) = _
  rw [entry_zero, WithTop.untopD_zero, NNReal.coe_zero, sub_zero, ← return_eq_times]
  rfl

theorem low_leg_eq (ω : Ω) :
    (CIRIndependentLegs.leg hBF hcont hnull F a hF ha z
      (0 : CIRFeller.State →ᵇ ℝ) 2 ω).1 = lowDuration hBF hcont hnull F a hF ha beta ω := by
  change StoppingTimeFiniteMean.realTime (times 3) ω -
      StoppingTimeFiniteMean.realTime (times 2) ω = _
  rw [← return_eq_times, ← upper_eq_times]
  rfl

theorem duration_integrable (hab : a < beta) :
    Integrable (duration hBF hcont hnull F a hF ha beta) μ :=
  (CIRTwoPointCycles.cycles_integrable hBF hcont hnull F a hF ha ha hab
    (0 : CIRFeller.State →ᵇ ℝ) 1).fst.congr
      (ae_of_all _ (cycle_length_eq hBF hcont hnull F a hF ha beta))

theorem lowDuration_integrable (hab : a < beta) :
    Integrable (lowDuration hBF hcont hnull F a hF ha beta) μ :=
  (CIRIndependentLegs.leg_integrable hBF hcont hnull F a hF ha z
    (CIRTwoPointCycles.target_pos ha hab) (0 : CIRFeller.State →ᵇ ℝ) 2).fst.congr
      (ae_of_all _ (low_leg_eq hBF hcont hnull F a hF ha beta))

theorem upperDuration_integrable (hab : a < beta) :
    Integrable (upperDuration hBF hcont hnull F a hF ha beta) μ := by
  unfold upperDuration
  rw [upper_eq_firstHit]
  exact (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F a hF ha beta (ha.trans hab)).2.1

theorem mean_duration (hab : a < beta) :
    (∫ ω, duration hBF hcont hnull F a hF ha beta ω ∂μ) = ContactArea.E F beta - ContactArea.E F a := by
  rw [ContactArea.E_sub_eq_duration hF ha (ha.trans hab)]
  have he := CIRTwoPointCycles.mean_length hBF hcont hnull F a hF ha ha hab
    (0 : CIRFeller.State →ᵇ ℝ)
  simpa only [cycle_length_eq] using he

theorem mean_upperDuration (hab : a < beta) :
    (∫ ω, upperDuration hBF hcont hnull F a hF ha beta ω ∂μ) =
      ContactArea.A F beta - ContactArea.A F a := by
  unfold upperDuration
  rw [upper_eq_firstHit,
    (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F a hF ha beta (ha.trans hab)).2.2,
    ActualCIRHittingMean.greenMean, ite_eq_left hab.le,
    ContactArea.A_sub_eq_upward hF ha (ha.trans hab)]

theorem mean_lowDuration_explicit (hab : a < beta) :
    (∫ ω, lowDuration hBF hcont hnull F a hF ha beta ω ∂μ) =
      (ContactArea.E F beta - ContactArea.E F a) -
        (ContactArea.A F beta - ContactArea.A F a) := by
  unfold lowDuration
  rw [integral_sub (duration_integrable hBF hcont hnull F a hF ha beta hab)
    (upperDuration_integrable hBF hcont hnull F a hF ha beta hab),
    mean_duration hBF hcont hnull F a hF ha beta hab,
    mean_upperDuration hBF hcont hnull F a hF ha beta hab]

theorem mean_lowDuration (hab : a < beta) :
    (∫ ω, lowDuration hBF hcont hnull F a hF ha beta ω ∂μ) = GreenPoisson.downward F a beta := by
  have hid := (CIRIndependentLegs.leg_identDistrib_firstMark hBF hcont hnull F a hF ha z
    (CIRTwoPointCycles.target_pos ha hab) (0 : CIRFeller.State →ᵇ ℝ) 1).comp measurable_fst
  have he := hid.integral_eq
  change (∫ ω, (CIRIndependentLegs.leg hBF hcont hnull F a hF ha z
    (0 : CIRFeller.State →ᵇ ℝ) 2 ω).1 ∂μ) =
    ∫ ω, (CIRFirstHitMarks.firstMark hBF hcont hnull F beta hF (ha.trans hab) a
      (0 : CIRFeller.State →ᵇ ℝ) ω).1 ∂μ at he
  rw [CIRFirstHitMarks.mean_length hBF hcont hnull F beta hF (ha.trans hab) a ha,
    ActualCIRHittingMean.greenMean, ite_eq_right hab.not_ge] at he
  simpa only [low_leg_eq] using he

theorem return_finite (hab : a < beta) :
    ∀ᵐ ω ∂μ, FourThresholdCycleRotation.returnTime (S).process a beta ω ≠ ⊤ := by
  rw [return_eq_times]
  exact CIRRegenerativeTimes.times_finite hBF hcont hnull F a hF ha z
    (CIRTwoPointCycles.target_pos ha hab) 3

def modeOccupation (gamma zeta : ℝ) (k : Fin 3) (ω : Ω) : ℝ :=
  FourThresholdCycleOccupations.occupation (S).process gamma a zeta beta k
    ((FourThresholdCycleRotation.returnTime (S).process a beta ω).untopD 0) ω

theorem modeOccupation_sum (gamma zeta : ℝ) (ω : Ω) :
    modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 0 ω +
      modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 1 ω +
      modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 2 ω =
        duration hBF hcont hnull F a hF ha beta ω :=
  FourThresholdCycleOccupations.partition gamma a zeta beta _ ω

def highUntil (gamma zeta : ℝ) : Ω → ℝ :=
  FourThresholdOccupationRenewal.untilUpper (S).process gamma a zeta beta (fun _ => 2)

theorem occupation_identity (gamma zeta : ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta) :
    ∀ᵐ ω ∂μ,
      modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 0 ω =
        lowDuration hBF hcont hnull F a hF ha beta ω ∧
      modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 1 ω =
        upperDuration hBF hcont hnull F a hF ha beta ω -
          highUntil hBF hcont hnull F a hF ha beta gamma zeta ω ∧
      modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 2 ω =
        highUntil hBF hcont hnull F a hF ha beta gamma zeta ω := by
  have hu : ∀ᵐ ω ∂μ, FourThresholdCycleRotation.upperTime (S).process beta ω ≠ ⊤ := by
    rw [upper_eq_firstHit]
    exact (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F a hF ha beta
      (ha.trans (haz.trans hzb))).1
  filter_upwards [hu, return_finite hBF hcont hnull F a hF ha beta (haz.trans hzb)] with ω hu hr
  obtain ⟨U, hU⟩ := WithTop.ne_top_iff_exists.mp hu
  obtain ⟨R, hR⟩ := WithTop.ne_top_iff_exists.mp hr
  have he := FourThresholdCycleOccupations.cycle_occupations gamma a zeta beta
    hga haz hzb (S).continuous ((S).initial ω) hU.symm hR.symm
  have hhit : hittingAfter (S).process {beta} 0 ω = (U : WithTop ℝ≥0) := by
    change ActualCIRHittingMean.firstHit hBF hcont hnull F a hF ha beta ω = _
    rw [← upper_eq_firstHit hBF hcont hnull F a hF ha beta]
    exact hU.symm
  simpa only [modeOccupation, lowDuration, duration, upperDuration, highUntil,
    FourThresholdOccupationRenewal.untilUpper, StoppingTimeFiniteMean.realTime,
    ← hU, ← hR, hhit, WithTop.untopD_coe] using he

theorem modeOccupation_integrable (gamma zeta : ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta) (k : Fin 3) :
    Integrable (modeOccupation hBF hcont hnull F a hF ha beta gamma zeta k) μ := by
  have hid := occupation_identity hBF hcont hnull F a hF ha beta gamma zeta hga haz hzb
  have hhigh := (CIRFourThresholdOccupation.actual_integrable_mean hBF hcont hnull F a hF ha
    gamma a zeta beta (ha.trans (haz.trans hzb)) 2).1
  fin_cases k
  · exact (lowDuration_integrable hBF hcont hnull F a hF ha beta (haz.trans hzb)).congr
      (hid.mono fun _ h => h.1.symm)
  · exact ((upperDuration_integrable hBF hcont hnull F a hF ha beta (haz.trans hzb)).sub hhigh).congr
      (hid.mono fun _ h => h.2.1.symm)
  · exact hhigh.congr (hid.mono fun _ h => h.2.2.symm)

theorem mean_low_mode (gamma zeta : ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta) :
    (∫ ω, modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 0 ω ∂μ) =
      GreenPoisson.downward F a beta := by
  rw [integral_congr_ae ((occupation_identity hBF hcont hnull F a hF ha beta gamma zeta
    hga haz hzb).mono fun _ h => h.1)]
  exact mean_lowDuration hBF hcont hnull F a hF ha beta (haz.trans hzb)

theorem mean_low_mode_explicit (gamma zeta : ℝ)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta) :
    (∫ ω, modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 0 ω ∂μ) =
      (ContactArea.E F beta - ContactArea.E F a) -
        (ContactArea.A F beta - ContactArea.A F a) := by
  rw [integral_congr_ae ((occupation_identity hBF hcont hnull F a hF ha beta gamma zeta
    hga haz hzb).mono fun _ h => h.1)]
  exact mean_lowDuration_explicit hBF hcont hnull F a hF ha beta (haz.trans hzb)

theorem mean_high_mode (gamma zeta : ℝ) (hg : 0 < gamma)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta) :
    (∫ ω, modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 2 ω ∂μ) =
      ContactArea.A F zeta - ContactArea.A F a +
        (ContactArea.E F beta - ContactArea.E F zeta) /
          (ContactArea.E F zeta - ContactArea.E F gamma) *
            (ContactArea.A F zeta - ContactArea.A F gamma) := by
  rw [integral_congr_ae ((occupation_identity hBF hcont hnull F a hF ha beta gamma zeta
    hga haz hzb).mono fun _ h => h.2.2)]
  exact CIRFourThresholdRenewal.high_mean_from_a hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb

theorem mean_middle_mode (gamma zeta : ℝ) (hg : 0 < gamma)
    (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta) :
    (∫ ω, modeOccupation hBF hcont hnull F a hF ha beta gamma zeta 1 ω ∂μ) =
      ContactArea.A F beta - ContactArea.A F zeta -
        (ContactArea.E F beta - ContactArea.E F zeta) /
          (ContactArea.E F zeta - ContactArea.E F gamma) *
            (ContactArea.A F zeta - ContactArea.A F gamma) := by
  have hh : Integrable (highUntil hBF hcont hnull F a hF ha beta gamma zeta) μ :=
    (CIRFourThresholdOccupation.actual_integrable_mean hBF hcont hnull F a hF ha
      gamma a zeta beta (ha.trans (haz.trans hzb)) 2).1
  rw [integral_congr_ae ((occupation_identity hBF hcont hnull F a hF ha beta gamma zeta
    hga haz hzb).mono fun _ h => h.2.1),
    integral_sub (upperDuration_integrable hBF hcont hnull F a hF ha beta (haz.trans hzb)) hh,
    mean_upperDuration hBF hcont hnull F a hF ha beta (haz.trans hzb)]
  have he := CIRFourThresholdRenewal.high_mean_from_a hBF hcont hnull F gamma a zeta beta
    hF hg hga haz hzb
  change (ContactArea.A F beta - ContactArea.A F a) -
    (∫ ω, FourThresholdOccupationRenewal.untilUpper (S).process gamma a zeta beta (fun _ => 2) ω ∂μ) = _
  rw [he]
  ring

end ItoPort.CIRFourThresholdCycleMeans
