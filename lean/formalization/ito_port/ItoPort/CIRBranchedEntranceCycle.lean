import ItoPort.CIRBranchedCycleMeans
import ItoPort.CanonicalEntranceClock

/-! # Entrance-zero branches are actual upper-only return cycles

Strict positivity removes the zero boundary pathwise. The resulting beta,
waypoint, z itinerary has genuine finite Green means, including the zero-length
last leg when the waypoint is z. No value of the scale primitive at zero is used.
-/

noncomputable section
namespace ItoPort.CIRBranchedEntranceCycle
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes CIRBranchedCycleMeans
open scoped NNReal Topology BoundedContinuousFunction Classical

variable {Ω : Type*}

def targets (beta d z : ℝ) (n : ℕ) : ℝ := if n = 0 then beta else if n = 1 then d else z

theorem targets_positive {beta d z : ℝ} (hb : 0 < beta) (hd : 0 < d) (hz : 0 < z) (n : ℕ) :
    0 < targets beta d z n := by unfold targets; split_ifs <;> assumption

theorem exit_zero_eq_first {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω) (beta : ℝ) :
    exitTime X 0 beta = hittingAfter X {beta} 0 := by
  funext ω
  rw [exitTime, exitFrom,
    ThresholdHittingPolicy.hitAfterStopping_of_coe (X := X)
      (S := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) (ω := ω) (a := 0) {0,beta} rfl]
  have hn : ∀ t, X t ω ≠ 0 := fun t => (hpos t ω).ne'
  simp [hittingAfter, hn]

theorem lowerEvent_zero_empty {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω) (beta : ℝ) :
    lowerEvent X 0 beta = ∅ := by
  ext ω
  change stoppedValue X (exitTime X 0 beta) ω = 0 ↔ False
  exact iff_false_intro ((hpos _ ω).ne')

/-- Literal branched return equals the three-target recursion on every positive path. -/
theorem return_zero_eq_times {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω)
    (z beta dLower d : ℝ) :
    returnTime X 0 z beta dLower d = ThresholdHittingPolicy.times X (targets beta d z) 3 := by
  change ThresholdHittingPolicy.hitAfterStopping X {z}
    ((lowerEvent X 0 beta).piecewise
      (ThresholdHittingPolicy.hitAfterStopping X {dLower} (exitTime X 0 beta))
      (ThresholdHittingPolicy.hitAfterStopping X {d} (exitTime X 0 beta))) = _
  rw [lowerEvent_zero_empty hpos beta, piecewise_empty, exit_zero_eq_first hpos beta]
  have hf : ThresholdHittingPolicy.hitAfterStopping X {beta} (fun _ => (0 : ℝ≥0)) =
      hittingAfter X {beta} 0 := by
    funext ω
    exact ThresholdHittingPolicy.hitAfterStopping_of_coe {beta} rfl
  change ThresholdHittingPolicy.hitAfterStopping X {z}
    (ThresholdHittingPolicy.hitAfterStopping X {d} (hittingAfter X {beta} 0)) =
    ThresholdHittingPolicy.hitAfterStopping X {z}
      (ThresholdHittingPolicy.hitAfterStopping X {d}
        (ThresholdHittingPolicy.hitAfterStopping X {beta} (fun _ => (0 : ℝ≥0))))
  rw [hf]

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F z beta : ℝ) (hF : 1 < F) (hz : 0 < z) (hzb : z < beta)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "rt" => StoppingTimeFiniteMean.realTime
local notation "f0" => (0 : CIRFeller.State →ᵇ ℝ)
include hzb

theorem entrance_return_finite (dLower d : ℝ) (hd : 0 < d) :
    ∀ᵐ ω ∂μ, returnTime (S).process 0 z beta dLower d ω ≠ ⊤ := by
  rw [return_zero_eq_times (S).positive]
  exact CIRRegenerativeTimes.times_finite hBF hcont hnull F z hF hz (targets beta d z)
    (targets_positive (hz.trans hzb) hd hz) 3

/-- The actual upper-only itinerary has the sum of its three Green means. -/
theorem entrance_duration_mean (dLower d : ℝ) (hd : 0 < d) :
    Integrable (rt (returnTime (S).process 0 z beta dLower d)) μ ∧
    (∫ ω, rt (returnTime (S).process 0 z beta dLower d) ω ∂μ) =
      ActualCIRHittingMean.greenMean F z beta + ActualCIRHittingMean.greenMean F beta d +
        ActualCIRHittingMean.greenMean F d z := by
  let Z := targets beta d z
  let L := CIRIndependentLegs.leg hBF hcont hnull F z hF hz Z f0
  have hZ := targets_positive (hz.trans hzb) hd hz
  have hi (n : ℕ) : Integrable (fun ω => (L n ω).1) μ :=
    (CIRIndependentLegs.leg_integrable hBF hcont hnull F z hF hz Z hZ f0 n).fst
  have h0 : L 0 = CIRFirstHitMarks.firstMark hBF hcont hnull F z hF hz beta f0 :=
    CIRIndependentLegs.mark_zero_eq_firstMark hBF hcont hnull F z hF hz beta f0
  have h1 := (CIRIndependentLegs.leg_identDistrib_firstMark hBF hcont hnull F z hF hz Z hZ f0 0).comp measurable_fst
  have h2 := (CIRIndependentLegs.leg_identDistrib_firstMark hBF hcont hnull F z hF hz Z hZ f0 1).comp measurable_fst
  have hm0 : (∫ ω, (L 0 ω).1 ∂μ) = ActualCIRHittingMean.greenMean F z beta := by
    rw [h0]
    exact CIRFirstHitMarks.mean_length hBF hcont hnull F z hF hz beta (hz.trans hzb) f0
  have hm1 : (∫ ω, (L 1 ω).1 ∂μ) = ActualCIRHittingMean.greenMean F beta d := by
    have he := h1.integral_eq
    change (∫ ω, (L 1 ω).1 ∂μ) = ∫ ω,
      (CIRFirstHitMarks.firstMark hBF hcont hnull F beta hF (hz.trans hzb) d f0 ω).1 ∂μ at he
    exact he.trans (CIRFirstHitMarks.mean_length hBF hcont hnull F beta hF (hz.trans hzb) d hd f0)
  have hm2 : (∫ ω, (L 2 ω).1 ∂μ) = ActualCIRHittingMean.greenMean F d z := by
    have he := h2.integral_eq
    change (∫ ω, (L 2 ω).1 ∂μ) = ∫ ω,
      (CIRFirstHitMarks.firstMark hBF hcont hnull F d hF hd z f0 ω).1 ∂μ at he
    exact he.trans (CIRFirstHitMarks.mean_length hBF hcont hnull F d hF hd z hz f0)
  have he : rt (returnTime (S).process 0 z beta dLower d) =
      fun ω => (L 0 ω).1 + (L 1 ω).1 + (L 2 ω).1 := by
    rw [return_zero_eq_times (S).positive]
    funext ω
    change rt (ThresholdHittingPolicy.times (S).process Z 3) ω =
      (rt (ThresholdHittingPolicy.times (S).process Z 1) ω - rt (fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) ω) +
      (rt (ThresholdHittingPolicy.times (S).process Z 2) ω - rt (ThresholdHittingPolicy.times (S).process Z 1) ω) +
      (rt (ThresholdHittingPolicy.times (S).process Z 3) ω - rt (ThresholdHittingPolicy.times (S).process Z 2) ω)
    have hz0 : rt (fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) ω = 0 := rfl
    rw [hz0]
    ring
  refine ⟨(((hi 0).add (hi 1)).add (hi 2)).congr (ae_of_all _ fun ω => congrFun he.symm ω), ?_⟩
  rw [he]
  dsimp only
  have hi01 : Integrable (fun ω => (L 0 ω).1 + (L 1 ω).1) μ := (hi 0).add (hi 1)
  rw [integral_add hi01 (hi 2), integral_add (hi 0) (hi 1), hm0, hm1, hm2]

/-- Entrance nonmirror cycle z→beta→a→z, without scale evaluation at zero. -/
theorem nonmirror_mean (a : ℝ) (ha : 0 < a) (haz : a < z) :
    Integrable (rt (returnTime (S).process 0 z beta z a)) μ ∧
    (∫ ω, rt (returnTime (S).process 0 z beta z a) ω ∂μ) =
      CanonicalEntranceClock.entryDuration F a beta := by
  have hm := entrance_duration_mean hBF hcont hnull F z beta hF hz hzb z a ha
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [greenMean_up hF hz hzb.le, greenMean_down hF ha (haz.trans hzb), greenMean_up hF ha haz.le]
  unfold CanonicalEntranceClock.entryDuration
  ring

/-- Entrance mirror cycle z→beta→z; its extra final z-search has zero duration. -/
theorem mirror_mean (b : ℝ) :
    Integrable (rt (returnTime (S).process 0 z beta b z)) μ ∧
    (∫ ω, rt (returnTime (S).process 0 z beta b z) ω ∂μ) =
      CanonicalMirrorClock.entryJump F 0 z b beta := by
  have hm := entrance_duration_mean hBF hcont hnull F z beta hF hz hzb b z hz
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [greenMean_up hF hz hzb.le, greenMean_down hF hz hzb, greenMean_up hF hz le_rfl]
  simp only [CanonicalMirrorClock.entryJump, lt_self_iff_false, ite_false]
  ring

end ItoPort.CIRBranchedEntranceCycle
