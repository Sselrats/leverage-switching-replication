import ItoPort.CIRFourThresholdOccupation
import ItoPort.CIRExitTrialMoments

/-! Expected actual four-threshold occupations from stopped-event renewal.

The lower-exit probability and the renewal equations are consequences of the
actual CIR path. The resulting geometric factor is obtained from two finite
expectation equations, without assuming an infinite reward decomposition.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRFourThresholdRenewal
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology
open FourThresholdOccupationRenewal CIRFourThresholdOccupation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma a zeta beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
  (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)

local notation "hz" => lt_trans (lt_trans hg hga) haz
local notation "hb" => lt_trans (lt_trans (lt_trans hg hga) haz) hzb
local notation "S" => ActualCIRControl.solution hBF hcont hnull F zeta hF hz

include hga haz hzb

theorem middle_expected :
    (∫ ω, untilUpper (S).process gamma a zeta beta (fun _ => 1) ω ∂μ) =
      (ContactArea.E F beta-ContactArea.E F zeta) /
        (ContactArea.E F beta-ContactArea.E F gamma) *
        canonicalMean F gamma hF hg gamma a zeta beta 2 := by
  classical
  let τ := CIRTwoSidedExit.time hBF hcont hnull F zeta hF hz gamma beta
  let s := BrownianStoppingRestartAE.finiteTime τ
  let A := {ω | CIRTwoSidedExit.terminal hBF hcont hnull F zeta hF hz gamma beta ω = gamma}
  have ht := CIRTwoSidedExit.time_stopping hBF hcont hnull F zeta hF hz gamma beta
  have hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := (ae_lt_top ht.measurable'
    (CIRTwoSidedExit.time_finite_mean hBF hcont hnull F zeta hF hz gamma beta hb)).mono
      (fun _ h => h.ne)
  have hsf := BrownianStoppingRestartAE.finiteTime_isStoppingTime ht hf hnull
  have hm := measurable_stoppedValue
    ((ActualCIRControl.solution_adapted hBF hcont hnull F zeta hF hz).isStronglyProgressive_of_continuous
      (S).continuous) hsf
  have hm' : Measurable[ht.measurableSpace] (fun ω => (S).process (s ω) ω) :=
    hm.mono (hsf.measurableSpace_mono ht (fun ω => WithTop.coe_untopD_le (τ ω) 0)) le_rfl
  have hA : MeasurableSet[ht.measurableSpace] A := hm' (measurableSet_singleton gamma)
  have he := expected_shift_on_event hBF hcont hnull F zeta hF hz
    gamma a zeta beta hb 2 ht hf hg hA (ae_of_all _ fun _ h => h)
  have hco := BrownianStoppingRestartAE.coe_finiteTime_ae hf
  have hboundary := CIRTwoSidedExit.terminal_boundary hBF hcont hnull F zeta hF hz
    (hga.trans haz) hzb
  have hbeta := (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F zeta hF hz beta hb).1
  have hid : untilUpper (S).process gamma a zeta beta (fun _ => 1) =ᵐ[μ]
      A.indicator (untilUpper (ThresholdCycleShift.shift (S).process s)
        gamma a zeta beta (fun _ => 2)) := by
    filter_upwards [hco,hboundary,hbeta] with ω hτ hbd hβ
    have hs : FourThresholdPolicy.times (S).process gamma a zeta beta (fun _ => 1) 1 ω =
        (s ω : WithTop ℝ≥0) := by
      rw [first_middle_time,
        CIRExitTrialMoments.boundary_hit_eq_exit (S).continuous ω
          (by rw [(S).initial]; exact ⟨hga.trans haz,hzb⟩)]
      exact hτ.symm
    by_cases hmem : ω ∈ A
    · rw [indicator_of_mem hmem]
      obtain ⟨T,hT⟩ := WithTop.ne_top_iff_exists.mp hβ
      exact middle_failure gamma a zeta beta hga haz hzb (S).continuous s hs hmem hT.symm
    · rw [indicator_of_notMem hmem]
      exact middle_success gamma a zeta beta hga haz hzb (S).continuous hs (hbd.resolve_left hmem)
  rw [integral_congr_ae hid, he.2,
    CIRExitTrialMoments.lower_probability hBF hcont hnull F gamma zeta beta hF hg
      (hga.trans haz) hzb]

include hBF hcont hnull in
theorem canonical_middle_mean :
    canonicalMean F zeta hF hz gamma a zeta beta 1 =
      (ContactArea.E F beta-ContactArea.E F zeta) /
        (ContactArea.E F zeta-ContactArea.E F gamma) * GreenPoisson.upward F zeta gamma := by
  have hm := middle_expected hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb
  rw [(actual_integrable_mean hBF hcont hnull F zeta hF hz gamma a zeta beta hb 1).2] at hm
  have hh := high_expected hBF hcont hnull F gamma hF hg gamma a zeta beta
    hga haz hzb (hga.trans haz).le
  rw [(actual_integrable_mean hBF hcont hnull F gamma hF hg gamma a zeta beta hb 2).2,
    ActualCIRHittingMean.greenMean, ite_eq_left (hga.trans haz).le] at hh
  have hd := CanonicalEntryClock.scale_difference_pos hF hg ((hga.trans haz).trans hzb)
  have hzγ := CanonicalEntryClock.scale_difference_pos hF hg (hga.trans haz)
  have hm' : canonicalMean F zeta hF hz gamma a zeta beta 1 *
      (ContactArea.E F beta-ContactArea.E F gamma) =
        (ContactArea.E F beta-ContactArea.E F zeta) *
          canonicalMean F gamma hF hg gamma a zeta beta 2 := by
    rw [hm]
    field_simp [hd.ne']
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hzγ.ne').2
  rw [hh] at hm'
  nlinarith [hm']

/-- The paper's actual high-mode time T3, starting at a in high mode. -/
theorem high_mean_from_a :
    (∫ ω, untilUpper (ActualCIRControl.solution hBF hcont hnull F a hF (hg.trans hga)).process
      gamma a zeta beta (fun _ => 2) ω ∂μ) =
      ContactArea.A F zeta-ContactArea.A F a +
        (ContactArea.E F beta-ContactArea.E F zeta) /
          (ContactArea.E F zeta-ContactArea.E F gamma) *
          (ContactArea.A F zeta-ContactArea.A F gamma) := by
  rw [high_expected hBF hcont hnull F a hF (hg.trans hga) gamma a zeta beta
    hga haz hzb haz.le, ActualCIRHittingMean.greenMean, ite_eq_left haz.le,
    canonical_middle_mean hBF hcont hnull F gamma a zeta beta hF hg hga haz hzb,
    ContactArea.A_sub_eq_upward hF (hg.trans hga) hz,
    ContactArea.A_sub_eq_upward hF hg hz]

end ItoPort.CIRFourThresholdRenewal
