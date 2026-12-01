import ItoPort.CIRRegenerativeMarks
import ItoPort.CIRFirstHitMarks
import ItoPort.StoppedMarkIndependence

/-!
# Independent actual CIR threshold legs

The original sequential hitting times produce a jointly independent family
of elapsed-time/occupation/variation marks. Their individual laws are those
of genuine first hits of a fresh CIR with the prescribed starting level.
The entry mark is retained. No iid or moment premise is imposed on the path.
-/

noncomputable section
namespace ItoPort.CIRIndependentLegs
open MeasureTheory ProbabilityTheory Set
open MathFin.ItoLocalMartingale
open scoped NNReal Topology BoundedContinuousFunction
open CIRRegenerativeMarks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- The interval from the sentinel time zero to the first hit is the same
actual first-hit mark used by the Green estimates. -/
theorem mark_zero_eq_firstMark (b : ℝ) (f : CIRFeller.State →ᵇ ℝ) :
    mark (S).process f (fun _ => (0 : WithTop ℝ≥0))
      (ThresholdHittingPolicy.hitAfterStopping (S).process {b} (fun _ => 0)) =
      CIRFirstHitMarks.firstMark hBF hcont hnull F x hF hx b f := by
  have he : ThresholdHittingPolicy.hitAfterStopping (S).process {b}
      (fun _ => (0 : WithTop ℝ≥0)) =
      ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx b := by
    funext ω
    exact ThresholdHittingPolicy.hitAfterStopping_of_coe {b} rfl
  funext ω
  rw [he]
  simp only [mark, StoppingTimeFiniteMean.realTime, WithTop.untopD_zero,
    NNReal.coe_zero, sub_zero]
  rw [CIRCycleOccupation.atStop_eq_integral, CIRCycleOccupation.atStop_eq_integral]
  simp only [WithTop.untopD_zero]
  change (_, (CIRCycleOccupation.primitive (rate (S).process f) _ ω -
    CIRCycleOccupation.primitive (rate (S).process f) 0 ω), _) = _
  rw [CIRCycleOccupation.primitive_zero, sub_zero]
  rfl

/-- The actual Green reference mark has the same canonical law as any later
excursion with this fixed initial state. -/
theorem firstMark_hasLaw (b : ℝ) (hb : 0 < b) (f : CIRFeller.State →ᵇ ℝ) :
    HasLaw (CIRFirstHitMarks.firstMark hBF hcont hnull F x hF hx b f)
      (canonicalMarkLaw F x hF hx b f) μ := by
  have h := mark_hasLaw hBF hcont hnull F x hF hx
    (isStoppingTime_const 𝓕 (0 : ℝ≥0)) (ae_of_all μ fun _ => WithTop.coe_ne_top)
    hx (ae_of_all μ fun ω => (S).initial ω) b hb f
  simp only [WithTop.coe_zero] at h
  rwa [mark_zero_eq_firstMark hBF hcont hnull F x hF hx] at h

/-- Leg zero includes entry; later legs are the literal consecutive hits. -/
def leg (z : ℕ → ℝ) (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) : Ω → Mark :=
  mark (S).process f (ThresholdHittingPolicy.times (S).process z n)
    (ThresholdHittingPolicy.times (S).process z (n + 1))

theorem leg_stopped_measurable (z : ℕ → ℝ) (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    Measurable[(ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
      (n + 1)).measurableSpace] (leg hBF hcont hnull F x hF hx z f n) := by
  exact mark_measurable (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx)
    (S).continuous (S).positive f
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous n)
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous (n + 1))
    (fun ω => ThresholdHittingPolicy.times_mono z ω (Nat.le_succ n))

theorem leg_measurable (z : ℕ → ℝ) (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    Measurable (leg hBF hcont hnull F x hF hx z f n) :=
  (leg_stopped_measurable hBF hcont hnull F x hF hx z f n).mono
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
      (n + 1)).measurableSpace_le le_rfl

/-- Actual independence of a new leg from the full supplied stopped past. -/
theorem leg_indep_past (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    Indep (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
      (n + 1)).measurableSpace
      (MeasurableSpace.comap (leg hBF hcont hnull F x hF hx z f (n + 1)) inferInstance) μ := by
  let hτ := ThresholdHittingPolicy.times_isStoppingTime z
    (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous (n + 1)
  have hZ : @Measurable Ω Ω hτ.measurableSpace hτ.measurableSpace id := measurable_id
  have hi := @mark_indepFun Ω mΩ μ _ B 𝓕 hBF hcont hnull F x hF hx
    Ω hτ.measurableSpace _ hτ
    (CIRRegenerativeTimes.times_finite hBF hcont hnull F x hF hx z hz (n + 1))
    (z n) (hz n) (CIRRegenerativeTimes.state_at_times hBF hcont hnull F x hF hx z hz n)
    (z (n + 1)) (hz (n + 1)) f id hZ
  simpa only [IndepFun, Kernel.IndepFun, MeasurableSpace.comap_id, Indep, leg,
    ThresholdHittingPolicy.times, ThresholdHittingPolicy.timesFrom] using hi

/-- Joint independence includes the actual delayed entry segment. -/
theorem legs_iIndepFun (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : CIRFeller.State →ᵇ ℝ) :
    iIndepFun (leg hBF hcont hnull F x hF hx z f) μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous (n + 1))
    (fun ω n m hnm => ThresholdHittingPolicy.times_mono z ω (Nat.add_le_add_right hnm 1))
    (leg_stopped_measurable hBF hcont hnull F x hF hx z f)
  exact leg_indep_past hBF hcont hnull F x hF hx z hz f

/-- Every positive-index leg has the genuine canonical first-hit law from
its previous target to its next target. -/
theorem leg_hasLaw (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    HasLaw (leg hBF hcont hnull F x hF hx z f (n + 1))
      (canonicalMarkLaw F (z n) hF (hz n) (z (n + 1)) f) μ := by
  exact mark_hasLaw hBF hcont hnull F x hF hx
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous (n + 1))
    (CIRRegenerativeTimes.times_finite hBF hcont hnull F x hF hx z hz (n + 1))
    (hz n) (CIRRegenerativeTimes.state_at_times hBF hcont hnull F x hF hx z hz n)
    (z (n + 1)) (hz (n + 1)) f

/-- Green moments of an actual fresh first hit can be transferred to the
corresponding later leg without identifying two repaired representatives. -/
theorem leg_identDistrib_firstMark (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    IdentDistrib (leg hBF hcont hnull F x hF hx z f (n + 1))
      (CIRFirstHitMarks.firstMark hBF hcont hnull F (z n) hF (hz n) (z (n + 1)) f) μ μ := by
  have h1 := leg_hasLaw hBF hcont hnull F x hF hx z hz f n
  have h2 := firstMark_hasLaw hBF hcont hnull F (z n) hF (hz n)
    (z (n + 1)) (hz (n + 1)) f
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

/-- Every mark has a genuine integrable duration, signed reward, and variation. -/
theorem leg_integrable (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    Integrable (leg hBF hcont hnull F x hF hx z f n) μ := by
  cases n with
  | zero =>
    change Integrable (mark (S).process f (fun _ => 0)
      (ThresholdHittingPolicy.hitAfterStopping (S).process {z 0} (fun _ => 0))) μ
    rw [mark_zero_eq_firstMark hBF hcont hnull F x hF hx]
    exact CIRFirstHitMarks.firstMark_integrable hBF hcont hnull F x hF hx (z 0) (hz 0) f
  | succ n =>
    apply (leg_identDistrib_firstMark hBF hcont hnull F x hF hx z hz f n).integrable_iff.mpr
    exact CIRFirstHitMarks.firstMark_integrable hBF hcont hnull F (z n) hF (hz n)
      (z (n + 1)) (hz (n + 1)) f

end ItoPort.CIRIndependentLegs
