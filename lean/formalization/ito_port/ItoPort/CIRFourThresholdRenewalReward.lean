import ItoPort.CIRFourThresholdRegeneration
import ItoPort.CIRFourThresholdMarkIntegrability
import ItoPort.RegenerativeVariationRenewal
import ItoPort.CountedOccupationVariation

/-! # Actual renewal reward for the four-threshold CIR policy

The cycle marks are the original policy's duration, held reward, absolute
held reward, and closed-horizon intervention count. Their actual restart law
and genuine first-cycle Green integrability supply the renewal inputs.
The deterministic initial mark is zero because this a-start, mode-2 policy
has no intervention at time zero; that fact is proved from its first target.
-/

noncomputable section
namespace ItoPort.CIRFourThresholdRenewalReward
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal Topology BigOperators

def charge (cost : ℝ) (z : FourThresholdCycleMarksPath.Mark) : IIDDelayedRenewalReward.Mark :=
  (z.1, z.2.1 - cost * z.2.2.2, z.2.2.1 + |cost| * z.2.2.2)

theorem charge_measurable (cost : ℝ) : Measurable (charge cost) := by
  unfold charge
  fun_prop

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F gamma a zeta beta : ℝ) (hF : 1 < F) (ha : 0 < a)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F a hF ha
local notation "X" => CIRConstructedProcess.Solution.process (ActualCIRControl.solution hBF hcont hnull F a hF ha)
local notation "hX" => ActualCIRControl.solution_adapted hBF hcont hnull F a hF ha
local notation "rawTimes" => FourThresholdRegenerationPath.cycleTimes
  (CIRConstructedProcess.Solution.process (ActualCIRControl.solution hBF hcont hnull F a hF ha)) a beta
local notation "tau" => FourThresholdPolicy.times
  (CIRConstructedProcess.Solution.process (ActualCIRControl.solution hBF hcont hnull F a hF ha))
  gamma a zeta beta (fun (_ : Ω) => (2 : Fin 3))
local notation "P" => FourThresholdRewardPath.primitive
  (CIRConstructedProcess.Solution.process (ActualCIRControl.solution hBF hcont hnull F a hF ha))
  gamma a zeta beta (fun (_ : Ω) => (2 : Fin 3))
local notation "M" => FourThresholdCycleMarksPath.mark
  (CIRConstructedProcess.Solution.process (ActualCIRControl.solution hBF hcont hnull F a hF ha)) gamma a zeta beta

def clock (n : ℕ) (ω : Ω) : ℝ≥0 := (rawTimes n ω).untopD 0

variable (f : Fin 3 → ℝ → ℝ) (cost : ℝ)

def netReward (T : ℝ≥0) (ω : Ω) : ℝ := P f T ω - cost * SwitchingCount.count tau T ω

def variation (T : ℝ≥0) (ω : Ω) : ℝ :=
  P (fun i y => |f i y|) T ω + |cost| * SwitchingCount.count tau T ω

def marks : ℕ → Ω → IIDDelayedRenewalReward.Mark
  | 0, _ => 0
  | n + 1, ω => charge cost (M f n ω)

local notation "R" => clock hBF hcont hnull F a beta hF ha
local notation "Z" => marks hBF hcont hnull F gamma a zeta beta hF ha f cost
local notation "A" => netReward hBF hcont hnull F gamma a zeta beta hF ha f cost
local notation "V" => variation hBF hcont hnull F gamma a zeta beta hF ha f cost

variable (hga : gamma < a) (haz : a < zeta) (hzb : zeta < beta)
  (hf : ∀ i, Continuous (f i))

include hf

theorem marks_stopped_measurable (n : ℕ) :
    Measurable[(CIRFourThresholdRegeneration.cycle_stopping hBF hcont hnull F a beta hF ha n).measurableSpace]
      (Z n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    exact (charge_measurable cost).comp
      (FourThresholdCycleMarksPath.mark_stopped_measurable gamma a zeta beta hX (S).continuous f hf n)

theorem marks_measurable (n : ℕ) : Measurable (Z n) :=
  (marks_stopped_measurable hBF hcont hnull F gamma a zeta beta hF ha f cost hf n).mono
    (CIRFourThresholdRegeneration.cycle_stopping hBF hcont hnull F a beta hF ha n).measurableSpace_le le_rfl

include hga haz hzb

theorem marks_independent : iIndepFun Z μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => CIRFourThresholdRegeneration.cycle_stopping hBF hcont hnull F a beta hF ha n)
    (fun ω => FourThresholdCycleMarksPath.cycleTimes_mono a beta ω)
    (marks_stopped_measurable hBF hcont hnull F gamma a zeta beta hF ha f cost hf)
  intro n
  have hm : Measurable[MeasurableSpace.comap (M f n) inferInstance] (Z (n + 1)) :=
    (charge_measurable cost).comp (Measurable.of_comap_le le_rfl)
  apply (Indep_iff _ _ μ).2
  intro s t hs ht
  exact (Indep_iff _ _ μ).1
    (CIRFourThresholdRegeneration.mark_indep_past hBF hcont hnull F gamma a zeta beta hF ha
      hga haz hzb f hf n) s t hs (hm.comap_le _ ht)

theorem marks_identDistrib (n : ℕ) : IdentDistrib (Z (n + 1)) (Z 1) μ μ :=
  (CIRFourThresholdRegeneration.marks_identDistrib hBF hcont hnull F gamma a zeta beta hF ha
    hga haz hzb f hf n 0).comp (charge_measurable cost)

theorem first_cycle_integrable (hg : 0 < gamma)
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) : Integrable (Z 1) μ := by
  have hr : Integrable (M f 0) μ :=
    (CIRFourThresholdRegeneration.marks_identDistrib_firstMark hBF hcont hnull F gamma a zeta beta hF ha
      hga haz hzb f hf 0).integrable_iff.mpr
      (CIRFourThresholdMarkIntegrability.firstMark_integrable hBF hcont hnull F a hF ha beta gamma zeta
        hga haz hzb hg f hf hi)
  exact hr.fst.prodMk ((hr.snd.fst.sub (hr.snd.snd.snd.const_mul cost)).prodMk
    (hr.snd.snd.fst.add (hr.snd.snd.snd.const_mul |cost|)))

theorem mean_duration_pos : 0 < ∫ ω, (Z 1 ω).1 ∂μ := by
  have hid := (CIRFourThresholdRegeneration.marks_identDistrib_firstMark hBF hcont hnull F gamma a zeta beta hF ha
    hga haz hzb f hf 0).comp measurable_fst
  have he : (∫ ω, (M f 0 ω).1 ∂μ) =
      ∫ ω, (FourThresholdCycleMarksPath.firstMark X gamma a zeta beta f ω).1 ∂μ := hid.integral_eq
  change 0 < ∫ ω, (M f 0 ω).1 ∂μ
  rw [he]
  exact CIRFourThresholdMarkIntegrability.firstMark_mean_duration_pos hBF hcont hnull F a hF ha beta
    gamma zeta haz hzb f

omit hga hf in
theorem clock_finite : ∀ᵐ ω ∂μ, ∀ n, rawTimes n ω ≠ ⊤ :=
  ae_all_iff.mpr (fun n => CIRFourThresholdRegeneration.cycle_finite hBF hcont hnull F a zeta beta hF ha haz hzb n)

omit hga hf in
theorem clock_mono : ∀ᵐ ω ∂μ, Monotone (fun n => R n ω) := by
  filter_upwards [clock_finite hBF hcont hnull F a zeta beta hF ha haz hzb] with ω hfinit
  have he (n : ℕ) : (R n ω : WithTop ℝ≥0) = rawTimes n ω := by
    cases hn : rawTimes n ω with
    | top => exact (hfinit n hn).elim
    | coe t => simp only [clock, hn, WithTop.untopD_coe]
  intro n m hnm
  apply WithTop.coe_le_coe.mp
  rw [he n, he m]
  exact FourThresholdCycleMarksPath.cycleTimes_mono a beta ω hnm

omit hga hf in
theorem clock_unbounded : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < R n ω := by
  have h := CIRTwoPointCycles.starts_unbounded hBF hcont hnull F a hF ha ha (haz.trans hzb)
  simpa only [clock, FourThresholdRegenerationPath.cycleTimes_eq_twoPoint a beta (S).initial,
    CIRTwoPointCycles.startTime] using h

/-- Every raw coordinate is the increment of the original policy's
literal time, occupation, absolute occupation, and closed-horizon count. -/
theorem raw_coordinates : ∀ᵐ ω ∂μ, ∀ n,
    M f n ω =
      ((R (n + 1) ω : ℝ) - R n ω,
        P f (R (n + 1) ω) ω - P f (R n ω) ω,
        P (fun i y => |f i y|) (R (n + 1) ω) ω - P (fun i y => |f i y|) (R n ω) ω,
        (SwitchingCount.count tau (R (n + 1) ω) ω : ℝ) - SwitchingCount.count tau (R n ω) ω) := by
  filter_upwards [clock_finite hBF hcont hnull F a zeta beta hF ha haz hzb] with ω hfinit n
  have hp (m : ℕ) : FourThresholdCycleMarksPath.completedMark X gamma a zeta beta f (rawTimes m) ω =
      ((R m ω : ℝ), P f (R m ω) ω, P (fun i y => |f i y|) (R m ω) ω,
        (SwitchingCount.count tau (R m ω) ω : ℝ)) := by
    have ht : rawTimes m ω = (R m ω : WithTop ℝ≥0) := by
      cases hh : rawTimes m ω with
      | top => exact (hfinit m hh).elim
      | coe t => simp only [clock, hh, WithTop.untopD_coe]
    exact FourThresholdCycleMarksPath.prefix_eq gamma a zeta beta f hga haz hzb (S).continuous hf
      ((S).initial ω) m ht
  rw [FourThresholdCycleMarksPath.mark, hp (n + 1), hp n]
  rfl

theorem cycle_coordinates : ∀ᵐ ω ∂μ, ∀ n,
    (Z (n + 1) ω).1 = (R (n + 1) ω : ℝ) - R n ω ∧
    (Z (n + 1) ω).2.1 = A (R (n + 1) ω) ω - A (R n ω) ω ∧
    (Z (n + 1) ω).2.2 = V (R (n + 1) ω) ω - V (R n ω) ω := by
  filter_upwards [raw_coordinates hBF hcont hnull F gamma a zeta beta hF ha f hga haz hzb hf] with ω hh n
  simp only [marks, charge, hh n, netReward, variation]
  exact ⟨trivial, by ring, by ring⟩

omit hf in
theorem entry_coordinates : ∀ᵐ ω ∂μ, (Z 0 ω).1 = (R 0 ω : ℝ) ∧ (Z 0 ω).2.2 = V (R 0 ω) ω := by
  apply ae_of_all
  intro ω
  have hc := FourThresholdCycleMarksPath.count_zero gamma a zeta beta hga haz hzb (S).continuous ((S).initial ω)
  simp only [marks, clock, FourThresholdRegenerationPath.cycleTimes, WithTop.untopD_coe,
    NNReal.coe_zero, Prod.fst_zero, Prod.snd_zero, variation,
    FourThresholdRewardPath.primitive_zero, hc, Nat.cast_zero, mul_zero, add_zero, and_self]

omit hga haz hzb in
theorem rate_integrable (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => FourThresholdRewardPath.rate X gamma a zeta beta (fun _ => 2) f t ω)
      (timeMeasure_T T) :=
  SequentialHoldingReward.integrable_selector
    (FourThresholdOccupationPath.process_measurable gamma a zeta beta (fun _ => 2) ω)
    (fun i => ((hf i).comp ((S).continuous ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

omit hga haz hzb in
theorem netReward_measurable (T : ℝ≥0) : Measurable (A T) := by
  have hτ (n : ℕ) (_ : 1 ≤ n) : Measurable (tau n) :=
    (FourThresholdPolicy.times_isStoppingTime gamma a zeta beta (fun _ => 2) hX (S).continuous measurable_const n).measurable'
  have hι (n : ℕ) : Measurable (FourThresholdPolicy.labels X gamma a zeta beta (fun _ => 2) n) :=
    (FourThresholdPolicy.labels_measurable_at gamma a zeta beta (fun _ => 2) hX (S).continuous measurable_const n).mono
      (FourThresholdPolicy.times_isStoppingTime gamma a zeta beta (fun _ => 2) hX (S).continuous measurable_const n).measurableSpace_le le_rfl
  have hp : Measurable (P f T) :=
    FourThresholdRewardPath.primitive_measurable gamma a zeta beta (fun _ => 2) f
      (T := fun _ => T) measurable_const (S).measurable (fun i => (hf i).measurable) hτ hι
  exact hp.sub (((measurable_of_countable ((↑) : ℕ → ℝ)).comp
    (SwitchingCount.measurable_count tau hτ T)).const_mul cost)

theorem variation_bounds (ω : Ω) :
    Monotone (fun T => V T ω) ∧ (∀ T, |A T ω| ≤ V T ω) ∧
      ∀ s t, s ≤ t → |A t ω - A s ω| ≤ V t ω - V s ω := by
  have hb := CountedOccupationVariation.bounds
    (fun T => rate_integrable hBF hcont hnull F gamma a zeta beta hF ha f hf T ω)
    (SwitchingCount.count_monotone
      (FourThresholdPolicy.noAccumulation gamma a zeta beta (fun _ => 2) hga haz hzb (S).continuous ω)) cost
  simpa only [Monotone, netReward, variation, FourThresholdRewardPath.primitive_eq_timeIntegral,
    FourThresholdRewardPath.rate, CountedOccupationVariation.reward,
    CountedOccupationVariation.variation] using hb

/-- The actual original-policy signed payoff is integrable at every finite
horizon, and its expected time average is the genuine charged cycle ratio. -/
theorem expected_netReward_tendsto (hg : 0 < gamma)
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    (∀ T : ℝ≥0, Integrable (A T) μ) ∧
      Tendsto (fun T : ℝ => (∫ ω, A T.toNNReal ω ∂μ) / T) atTop
        (𝓝 ((∫ ω, (Z 1 ω).2.1 ∂μ) / (∫ ω, (Z 1 ω).1 ∂μ))) := by
  have hb (ω : Ω) := variation_bounds hBF hcont hnull F gamma a zeta beta hF ha f cost hga haz hzb hf ω
  exact RegenerativeVariationRenewal.expected_reward_tendsto
    (marks_measurable hBF hcont hnull F gamma a zeta beta hF ha f cost hf)
    (marks_independent hBF hcont hnull F gamma a zeta beta hF ha f cost hga haz hzb hf)
    (marks_identDistrib hBF hcont hnull F gamma a zeta beta hF ha f cost hga haz hzb hf)
    (integrable_const 0)
    (first_cycle_integrable hBF hcont hnull F gamma a zeta beta hF ha f cost hga haz hzb hf hg hi)
    (mean_duration_pos hBF hcont hnull F gamma a zeta beta hF ha f cost hga haz hzb hf)
    (fun T => (netReward_measurable hBF hcont hnull F gamma a zeta beta hF ha f cost hf T).aestronglyMeasurable)
    (entry_coordinates hBF hcont hnull F gamma a zeta beta hF ha f cost hga haz hzb)
    (cycle_coordinates hBF hcont hnull F gamma a zeta beta hF ha f cost hga haz hzb hf)
    (clock_mono hBF hcont hnull F a zeta beta hF ha haz hzb)
    (ae_of_all _ fun ω => (hb ω).1) (ae_of_all _ fun ω => (hb ω).2)
    (clock_unbounded hBF hcont hnull F a zeta beta hF ha haz hzb)

/-- The limit is expressed directly through the literal first full cycle,
with its actual counted interventions and its explicit scale duration. -/
theorem expected_netReward_firstCycle (hg : 0 < gamma)
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    Tendsto (fun T : ℝ => (∫ ω, A T.toNNReal ω ∂μ) / T) atTop
      (𝓝 ((∫ ω, (FourThresholdCycleMarksPath.firstMark X gamma a zeta beta f ω).2.1 -
        cost * (FourThresholdCycleMarksPath.firstMark X gamma a zeta beta f ω).2.2.2 ∂μ) /
          (ContactArea.E F beta - ContactArea.E F a))) := by
  have hl := (expected_netReward_tendsto hBF hcont hnull F gamma a zeta beta hF ha f cost
    hga haz hzb hf hg hi).2
  have hd := CIRFourThresholdRegeneration.marks_identDistrib_firstMark hBF hcont hnull F gamma a zeta beta hF ha
    hga haz hzb f hf 0
  have hy : (∫ ω, (Z 1 ω).2.1 ∂μ) =
      ∫ ω, (FourThresholdCycleMarksPath.firstMark X gamma a zeta beta f ω).2.1 -
        cost * (FourThresholdCycleMarksPath.firstMark X gamma a zeta beta f ω).2.2.2 ∂μ :=
    (hd.comp (measurable_snd.fst.sub (measurable_snd.snd.snd.const_mul cost))).integral_eq
  have hL : (∫ ω, (Z 1 ω).1 ∂μ) =
      ∫ ω, (FourThresholdCycleMarksPath.firstMark X gamma a zeta beta f ω).1 ∂μ :=
    (hd.comp measurable_fst).integral_eq
  rw [hy, hL] at hl
  have ht : (∫ ω, (FourThresholdCycleMarksPath.firstMark X gamma a zeta beta f ω).1 ∂μ) =
      ContactArea.E F beta - ContactArea.E F a :=
    CIRFourThresholdCycleMeans.mean_duration hBF hcont hnull F a hF ha beta (haz.trans hzb)
  rwa [ht] at hl

end ItoPort.CIRFourThresholdRenewalReward
