import ItoPort.FourThresholdCycleMarksPath
import ItoPort.CIRRegenerativeFunctional
import ItoPort.StoppedMarkIndependence

/-! # Actual iid full cycles of the one four-threshold CIR policy

All cycle endpoints are actual successive a-to-beta-to-a hits. The marks are
differences of the original policy's completed reward/count prefixes. Their
canonical law and independence from the full supplied stopped filtration are
derived from actual CIR restart, not assumed iid excursions or surrogate clocks.
-/
noncomputable section
set_option quotPrecheck false
namespace ItoPort.CIRFourThresholdRegeneration
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal Topology
open FourThresholdCycleMarksPath

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma a zeta beta : ℝ) (hF : 1 < F) (ha : 0 < a)
  (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F a hF ha
local notation "R" => FourThresholdRegenerationPath.cycleTimes (S).process a beta
local notation "M" => FourThresholdCycleMarksPath.mark (S).process gamma a zeta beta

theorem cycle_stopping (n : ℕ) : IsStoppingTime 𝓕 (R n) :=
  cycleTimes_stopping a beta (ActualCIRControl.solution_adapted hBF hcont hnull F a hF ha)
    (S).continuous n

include haz hzb in
theorem cycle_finite (n : ℕ) : ∀ᵐ ω ∂μ, R n ω ≠ ⊤ := by
  rw [FourThresholdRegenerationPath.cycleTimes_eq_twoPoint a beta (S).initial n]
  exact CIRRegenerativeTimes.times_finite hBF hcont hnull F a hF ha
    (CIRTwoPointCycles.target a beta) (CIRTwoPointCycles.target_pos ha (haz.trans hzb)) (2*n+1)

include haz hzb in
theorem state_at_cycle (n : ℕ) :
    ∀ᵐ ω ∂μ, (S).process ((R n ω).untopD 0) ω = a := by
  cases n with
  | zero => exact ae_of_all _ (S).initial
  | succ n =>
    filter_upwards [cycle_finite hBF hcont hnull F a zeta beta hF ha haz hzb (n+1)] with ω hf
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    have he : R (n+1) ω = (((R (n+1) ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [←ht,WithTop.untopD_coe]
    exact ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous he

variable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))

def canonicalLaw : Measure Mark := gaussianLimit.map
  (fun w => functional gamma a zeta beta f (CIRLampertiFunctional.pathMap F a hF ha w))

include hga haz hzb hf

theorem mark_eq_future (n : ℕ) :
    M f n =ᵐ[μ] (fun ω => functional gamma a zeta beta f
      (fun t => (S).process ((R n ω).untopD 0+t) ω)) := by
  filter_upwards [cycle_finite hBF hcont hnull F a zeta beta hF ha haz hzb n,
    cycle_finite hBF hcont hnull F a zeta beta hF ha haz hzb (n+1)] with ω hs ht
  exact (mark_eq_firstMark_shift gamma a zeta beta f hga haz hzb (S).continuous hf
    ((S).initial ω) n hs ht).trans
    (functional_eq gamma a zeta beta
      (ThresholdCycleShift.shift (S).process (fun v => (R n v).untopD 0)) f ω).symm

/-- The same canonical whole-cycle law at every actual return. -/
theorem mark_hasLaw (n : ℕ) :
    HasLaw (M f n) (canonicalLaw F gamma a zeta beta hF ha f) μ := by
  have h := CIRRegenerativeFunctional.observable_hasLaw hBF hcont hnull F a hF ha
    (cycle_stopping hBF hcont hnull F a beta hF ha n)
    (cycle_finite hBF hcont hnull F a zeta beta hF ha haz hzb n) ha
    (state_at_cycle hBF hcont hnull F a zeta beta hF ha haz hzb n)
    (functional gamma a zeta beta f) (canonical_measurable gamma a zeta beta F hF ha f hf)
  exact h.congr (mark_eq_future hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf n)

/-- Independence from every original stopped-past observable, not merely
from a selected list of previous cycle rewards. -/
theorem mark_indepFun {E : Type*} [MeasurableSpace E] {Z : Ω → E} (n : ℕ)
    (hZ : Measurable[(cycle_stopping hBF hcont hnull F a beta hF ha n).measurableSpace] Z) :
    IndepFun Z (M f n) μ := by
  have h := CIRRegenerativeFunctional.observable_indepFun hBF hcont hnull F a hF ha
    (cycle_stopping hBF hcont hnull F a beta hF ha n)
    (cycle_finite hBF hcont hnull F a zeta beta hF ha haz hzb n) ha
    (state_at_cycle hBF hcont hnull F a zeta beta hF ha haz hzb n)
    (functional gamma a zeta beta f) (canonical_measurable gamma a zeta beta F hF ha f hf) hZ
  exact h.congr EventuallyEq.rfl
    (mark_eq_future hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf n).symm

theorem mark_indep_past (n : ℕ) :
    Indep (cycle_stopping hBF hcont hnull F a beta hF ha n).measurableSpace
      (MeasurableSpace.comap (M f n) inferInstance) μ := by
  let ht := cycle_stopping hBF hcont hnull F a beta hF ha n
  have hZ : @Measurable Ω Ω ht.measurableSpace ht.measurableSpace id := measurable_id
  have h := @mark_indepFun Ω mΩ μ _ B 𝓕 hBF hcont hnull F gamma a zeta beta hF ha
    hga haz hzb f hf Ω ht.measurableSpace id n hZ
  simpa only [IndepFun, Kernel.IndepFun, MeasurableSpace.comap_id, Indep] using h

/-- Joint independence of actual full duration/reward/variation/count marks. -/
theorem marks_iIndepFun : iIndepFun (M f) μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => cycle_stopping hBF hcont hnull F a beta hF ha (n+1))
    (fun ω n m hnm => cycleTimes_mono a beta ω (Nat.add_le_add_right hnm 1))
    (fun n => mark_stopped_measurable gamma a zeta beta
      (ActualCIRControl.solution_adapted hBF hcont hnull F a hF ha) (S).continuous f hf n)
  exact fun n => mark_indep_past hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf (n+1)

theorem marks_identDistrib (n m : ℕ) : IdentDistrib (M f n) (M f m) μ μ := by
  have hn := mark_hasLaw hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf n
  have hm := mark_hasLaw hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf m
  exact ⟨hn.aemeasurable,hm.aemeasurable,hn.map_eq.trans hm.map_eq.symm⟩

/-- The first full-cycle mark is the literal first-cycle observable, on the
proved common finite-cycle event. There is no extra initial alignment charge. -/
theorem mark_zero_eq_firstMark :
    M f 0 =ᵐ[μ] firstMark (S).process gamma a zeta beta f := by
  filter_upwards [mark_eq_future hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf 0]
    with ω he
  have he' : M f 0 ω = functional gamma a zeta beta f (fun t => (S).process t ω) := by
    simpa only [FourThresholdRegenerationPath.cycleTimes, WithTop.untopD_coe, zero_add] using he
  exact he'.trans (functional_eq gamma a zeta beta (S).process f ω)

theorem firstMark_hasLaw :
    HasLaw (firstMark (S).process gamma a zeta beta f)
      (canonicalLaw F gamma a zeta beta hF ha f) μ :=
  (mark_hasLaw hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf 0).congr
    (mark_zero_eq_firstMark hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf).symm

theorem marks_identDistrib_firstMark (n : ℕ) :
    IdentDistrib (M f n) (firstMark (S).process gamma a zeta beta f) μ μ := by
  have hn := mark_hasLaw hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf n
  have hm := firstMark_hasLaw hBF hcont hnull F gamma a zeta beta hF ha hga haz hzb f hf
  exact ⟨hn.aemeasurable,hm.aemeasurable,hn.map_eq.trans hm.map_eq.symm⟩

end ItoPort.CIRFourThresholdRegeneration
