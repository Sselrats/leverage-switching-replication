import ItoPort.CIRIntegrableRegenerativeMarks
import ItoPort.CIRIntegrableFirstHitMarks
import ItoPort.StoppedMarkIndependence

/-!
# Independent actual CIR legs with integrable, possibly unbounded sources

Each deterministic target leg may carry a different continuous source.
Its mark records elapsed time, signed occupation, and literal absolute
occupation. The actual supplied-model restart proves joint independence;
actual Gamma-L1 Green marks provide genuine first moments and integrability.
-/

noncomputable section
namespace ItoPort.CIRIntegrableIndependentLegs
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoLocalMartingale
open scoped NNReal Topology
open CIRIntegrableRegenerativeMarks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- The interval from the sentinel time zero to the first hit is the same
actual first-hit mark used by the Green estimates. -/
theorem mark_zero_eq_firstMark (b : ℝ) (f : ℝ → ℝ) :
    mark (S).process f (fun _ => (0 : WithTop ℝ≥0))
      (ThresholdHittingPolicy.hitAfterStopping (S).process {b} (fun _ => 0)) =
      CIRIntegrableFirstHitMarks.firstMark hBF hcont hnull F x hF hx b f := by
  have he : ThresholdHittingPolicy.hitAfterStopping (S).process {b}
      (fun _ => (0 : WithTop ℝ≥0)) =
      ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx b := by
    funext ω
    exact ThresholdHittingPolicy.hitAfterStopping_of_coe {b} rfl
  funext ω
  rw [he]
  simp only [mark, StoppingTimeFiniteMean.realTime, WithTop.untopD_zero,
    NNReal.coe_zero, sub_zero]
  simp only [CIRCycleOccupation.atStop_eq_integral]
  simp only [WithTop.untopD_zero]
  change (_, (CIRCycleOccupation.primitive (rate (S).process f) _ ω -
    CIRCycleOccupation.primitive (rate (S).process f) 0 ω),
    CIRCycleOccupation.primitive (rate (S).process (fun y => |f y|)) _ ω -
      CIRCycleOccupation.primitive (rate (S).process (fun y => |f y|)) 0 ω) = _
  rw [CIRCycleOccupation.primitive_zero, CIRCycleOccupation.primitive_zero, sub_zero, sub_zero]
  rfl

/-- The actual Green reference mark has the same canonical law as any later
excursion with this fixed initial state. -/
theorem firstMark_hasLaw (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) (hf : Continuous f) :
    HasLaw (CIRIntegrableFirstHitMarks.firstMark hBF hcont hnull F x hF hx b f)
      (canonicalMarkLaw F x hF hx b f) μ := by
  have h := mark_hasLaw hBF hcont hnull F x hF hx
    (isStoppingTime_const 𝓕 (0 : ℝ≥0)) (ae_of_all μ fun _ => WithTop.coe_ne_top)
    hx (ae_of_all μ fun ω => (S).initial ω) b hb f hf
  simp only [WithTop.coe_zero] at h
  rwa [mark_zero_eq_firstMark hBF hcont hnull F x hF hx] at h

/-- Leg zero includes entry; later legs are the literal consecutive hits. -/
def leg (z : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) : Ω → Mark :=
  mark (S).process (f n) (ThresholdHittingPolicy.times (S).process z n)
    (ThresholdHittingPolicy.times (S).process z (n + 1))

theorem leg_stopped_measurable (z : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (n : ℕ) :
    Measurable[(ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
      (n + 1)).measurableSpace] (leg hBF hcont hnull F x hF hx z f n) := by
  exact mark_measurable (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx)
    (S).continuous (f n) (hf n)
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous n)
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous (n + 1))
    (fun ω => ThresholdHittingPolicy.times_mono z ω (Nat.le_succ n))

theorem leg_measurable (z : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (n : ℕ) :
    Measurable (leg hBF hcont hnull F x hF hx z f n) :=
  (leg_stopped_measurable hBF hcont hnull F x hF hx z f hf n).mono
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
      (n + 1)).measurableSpace_le le_rfl

/-- Actual independence of a new leg from the full supplied stopped past. -/
theorem leg_indep_past (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (n : ℕ) :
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
    (z (n + 1)) (hz (n + 1)) (f (n + 1)) (hf (n + 1)) id hZ
  simpa only [IndepFun, Kernel.IndepFun, MeasurableSpace.comap_id, Indep, leg,
    ThresholdHittingPolicy.times, ThresholdHittingPolicy.timesFrom] using hi

/-- Joint independence includes the actual delayed entry segment. -/
theorem legs_iIndepFun (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) :
    iIndepFun (leg hBF hcont hnull F x hF hx z f) μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous (n + 1))
    (fun ω n m hnm => ThresholdHittingPolicy.times_mono z ω (Nat.add_le_add_right hnm 1))
    (leg_stopped_measurable hBF hcont hnull F x hF hx z f hf)
  exact leg_indep_past hBF hcont hnull F x hF hx z hz f hf

/-- Every positive-index leg has the genuine canonical first-hit law from
its previous target to its next target. -/
theorem leg_hasLaw (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (n : ℕ) :
    HasLaw (leg hBF hcont hnull F x hF hx z f (n + 1))
      (canonicalMarkLaw F (z n) hF (hz n) (z (n + 1)) (f (n + 1))) μ := by
  exact mark_hasLaw hBF hcont hnull F x hF hx
    (ThresholdHittingPolicy.times_isStoppingTime z
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous (n + 1))
    (CIRRegenerativeTimes.times_finite hBF hcont hnull F x hF hx z hz (n + 1))
    (hz n) (CIRRegenerativeTimes.state_at_times hBF hcont hnull F x hF hx z hz n)
    (z (n + 1)) (hz (n + 1)) (f (n + 1)) (hf (n + 1))

/-- Green moments of an actual fresh first hit can be transferred to the
corresponding later leg without identifying two repaired representatives. -/
theorem leg_identDistrib_firstMark (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (n : ℕ) :
    IdentDistrib (leg hBF hcont hnull F x hF hx z f (n + 1))
      (CIRIntegrableFirstHitMarks.firstMark hBF hcont hnull F (z n) hF (hz n) (z (n + 1)) (f (n + 1))) μ μ := by
  have h1 := leg_hasLaw hBF hcont hnull F x hF hx z hz f hf n
  have h2 := firstMark_hasLaw hBF hcont hnull F (z n) hF (hz n)
    (z (n + 1)) (hz (n + 1)) (f (n + 1)) (hf (n + 1))
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

/-- Every mark has a genuine integrable duration, signed reward, and variation. -/
theorem leg_integrable (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    (hi : ∀ n, Integrable (f n) (GammaMeasure.law F)) (n : ℕ) :
    Integrable (leg hBF hcont hnull F x hF hx z f n) μ := by
  cases n with
  | zero =>
    change Integrable (mark (S).process (f 0) (fun _ => 0)
      (ThresholdHittingPolicy.hitAfterStopping (S).process {z 0} (fun _ => 0))) μ
    rw [mark_zero_eq_firstMark hBF hcont hnull F x hF hx]
    exact CIRIntegrableFirstHitMarks.firstMark_integrable hBF hcont hnull F x hF hx (z 0) (hz 0) (hi 0)
  | succ n =>
    apply (leg_identDistrib_firstMark hBF hcont hnull F x hF hx z hz f hf n).integrable_iff.mpr
    exact CIRIntegrableFirstHitMarks.firstMark_integrable hBF hcont hnull F (z n) hF (hz n)
      (z (n + 1)) (hz (n + 1)) (hi (n + 1))


/-- Every actual mark has nonnegative elapsed time and bounds its signed
reward by its literal absolute-occupation coordinate, on the genuine event. -/
theorem leg_properties (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n)) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ (leg hBF hcont hnull F x hF hx z f n ω).1 ∧
      |(leg hBF hcont hnull F x hF hx z f n ω).2.1| ≤
        (leg hBF hcont hnull F x hF hx z f n ω).2.2 := by
  cases n with
  | zero =>
    have he : leg hBF hcont hnull F x hF hx z f 0 =
        CIRIntegrableFirstHitMarks.firstMark hBF hcont hnull F x hF hx (z 0) (f 0) :=
      mark_zero_eq_firstMark hBF hcont hnull F x hF hx (z 0) (f 0)
    rw [he]
    exact ae_of_all _ fun ω => ⟨StoppingTimeFiniteMean.realTime_nonneg _ ω,
      CIRIntegrableFirstHitMarks.reward_abs_le_variation hBF hcont hnull F x hF hx (z 0) (f 0) ω⟩
  | succ n =>
    have hP : MeasurableSet {v : Mark | 0 ≤ v.1 ∧ |v.2.1| ≤ v.2.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_snd.fst.abs measurable_snd.snd)
    apply (leg_identDistrib_firstMark hBF hcont hnull F x hF hx z hz f hf n).symm.ae_snd hP
    exact ae_of_all _ fun ω => ⟨StoppingTimeFiniteMean.realTime_nonneg _ ω,
      CIRIntegrableFirstHitMarks.reward_abs_le_variation hBF hcont hnull F (z n) hF (hz n)
        (z (n + 1)) (f (n + 1)) ω⟩

/-- The actual post-entry leg moments are the proved signed/absolute Green
means, not assumptions about a regenerative model. -/
theorem leg_means (z : ℕ → ℝ) (hz : ∀ n, 0 < z n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, Continuous (f n))
    (hi : ∀ n, Integrable (f n) (GammaMeasure.law F)) (n : ℕ) :
    (∫ ω, (leg hBF hcont hnull F x hF hx z f (n + 1) ω).1 ∂μ) =
        ActualCIRHittingMean.greenMean F (z n) (z (n + 1)) ∧
      (∫ ω, (leg hBF hcont hnull F x hF hx z f (n + 1) ω).2.1 ∂μ) =
        CIRIntegrableFirstHitMarks.greenReward F (z n) (z (n + 1)) (f (n + 1)) ∧
      (∫ ω, (leg hBF hcont hnull F x hF hx z f (n + 1) ω).2.2 ∂μ) =
        CIRIntegrableFirstHitMarks.greenReward F (z n) (z (n + 1)) (fun y => |f (n + 1) y|) := by
  have hd := leg_identDistrib_firstMark hBF hcont hnull F x hF hx z hz f hf n
  have hr := CIRIntegrableFirstHitMarks.firstMark_means hBF hcont hnull F (z n) hF (hz n)
    (z (n + 1)) (hz (n + 1)) (hi (n + 1))
  exact ⟨((hd.comp measurable_fst).integral_eq).trans hr.1,
    ((hd.comp measurable_snd.fst).integral_eq).trans hr.2.1,
    ((hd.comp measurable_snd.snd).integral_eq).trans hr.2.2⟩

end ItoPort.CIRIntegrableIndependentLegs
