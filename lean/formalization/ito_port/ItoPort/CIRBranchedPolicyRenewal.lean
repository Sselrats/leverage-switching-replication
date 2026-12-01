import ItoPort.BranchedCyclePolicyReward
import ItoPort.FourThresholdRewardPath
import ItoPort.CountedOccupationVariation
import ItoPort.RegenerativeVariationRenewal
import ItoPort.CIRBranchedEntranceMarks
import ItoPort.CIRBranchedCycleMarkBounds
import ItoPort.CIRBranchedIndependentMarks
import ItoPort.CanonicalCycleReward
import ItoPort.CIRBranchedClock
import ItoPort.BranchedCyclePolicyRegeneration

/-!
# Renewal reward of the original endpoint-branched switching policy

The cumulative reward and variation below are literal held occupations of
one indexed policy, with every closed-horizon intervention charged. Actual
branched return marks and their Brownian restart law supply the renewal
inputs; the unfinished-cycle bound is derived from absolute occupation and
monotonicity of the genuine indexed count.
-/

noncomputable section
namespace ItoPort.CIRBranchedPolicyRenewal
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*}

/-- Middle, lower-exit, upper-exit, and final-return holding rates. -/
def sources (f : Fin 3 → ℝ → ℝ) : CIRBranchedCycleMarkedMoments.Sources :=
  ![f 1, f 2, f 0, f 2, f 2]

theorem sources_continuous {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∀ i, Continuous (sources f i) := by
  intro i
  fin_cases i <;> apply hf

theorem sources_integrable {F : ℝ} {f : Fin 3 → ℝ → ℝ}
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    ∀ i, Integrable (sources f i) (GammaMeasure.law F) := by
  intro i
  fin_cases i <;> apply hi

def clock (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (CIRBranchedRegeneration.times X gamma z beta z a n ω).untopD 0

/-- A deterministic zero entry followed by the actual successive raw cycles. -/
def marks (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) : ℕ → Ω → IIDDelayedRenewalReward.Mark
  | 0, _ => 0
  | n + 1, ω => CIRBranchedCycleMarkedMoments.fromMark X gamma z beta z a
      (sources f) 2 3 cost (CIRBranchedRegeneration.times X gamma z beta z a n) ω

def runningReward (eta : ℝ) (level : Fin 3 → ℝ) (k : Fin 3) (x : ℝ) : ℝ :=
  GeneratorIdentity.reward eta (level k) x

theorem runningReward_continuous (eta : ℝ) (level : Fin 3 → ℝ) (k : Fin 3) :
    Continuous (runningReward eta level k) := by
  unfold runningReward GeneratorIdentity.reward
  fun_prop

theorem runningReward_integrable {F : ℝ} (hF : 1 < F)
    (eta : ℝ) (level : Fin 3 → ℝ) (k : Fin 3) :
    Integrable (runningReward eta level k) (GammaMeasure.law F) := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  exact (integrable_const _).sub (((GammaMeasure.integrable_id_law hF).const_mul _).div_const 2)

theorem first_running_mark_eq (X : ℝ≥0 → Ω → ℝ)
    (eta cost r i j gamma a z beta : ℝ) (ω : Ω) :
    (marks X gamma a z beta (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost 1 ω).2.1 =
      CanonicalCycleReward.nonmirrorNetReward X eta cost r i j gamma a z beta ω := by
  change CIRBranchedCycleMarkedMoments.fromReward X gamma z beta z a
    (sources (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j))) (fun _ => (0 : ℝ≥0)) ω -
    cost * CIRBranchedCycleMarkedMoments.branchCount
      (CIRBranchedCycleTimes.lowerEvent X gamma beta) 2 3 ω = _
  rw [CIRBranchedCycleMarkedMoments.fromReward_zero]
  unfold CanonicalCycleReward.nonmirrorNetReward
  dsimp only [sources, runningReward, ControlMenuMonotonicity.tripleLevels,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  congr 1
  classical
  by_cases h : ω ∈ CIRBranchedCycleTimes.lowerEvent X gamma beta <;>
    simp [CIRBranchedCycleMarkedMoments.branchCount, h]

theorem first_length_eq (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (ω : Ω) :
    (marks X gamma a z beta f cost 1 ω).1 =
      StoppingTimeFiniteMean.realTime (CIRBranchedCycleTimes.returnTime X gamma z beta z a) ω := by
  change _ - 0 = _
  exact sub_zero _

def netReward (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  CountedOccupationVariation.reward
    (fun t => FourThresholdRewardPath.rate X gamma a z beta (fun _ => 1) f t ω)
    (fun t => SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) t ω)
    cost T

def variation (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  CountedOccupationVariation.variation
    (fun t => FourThresholdRewardPath.rate X gamma a z beta (fun _ => 1) f t ω)
    (fun t => SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) t ω)
    cost T

theorem netReward_eq_primitive (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) :
    netReward X gamma a z beta f cost T ω =
      FourThresholdRewardPath.primitive X gamma a z beta (fun _ => 1) f T ω -
        cost * SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) T ω := by
  rw [FourThresholdRewardPath.primitive_eq_timeIntegral]
  rfl

theorem variation_eq_primitive (X : ℝ≥0 → Ω → ℝ) (gamma a z beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) :
    variation X gamma a z beta f cost T ω =
      FourThresholdRewardPath.primitive X gamma a z beta (fun _ => 1) (fun i y => |f i y|) T ω +
        |cost| * SwitchingCount.count (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) T ω := by
  rw [FourThresholdRewardPath.primitive_eq_timeIntegral]
  rfl

theorem path_rate_integrable {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) (gamma a z beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => FourThresholdRewardPath.rate X gamma a z beta (fun _ => 1) f t ω)
      (timeMeasure_T T) := by
  apply FiniteSwitchingIto.selected_integrable
    (fun i t => f i (X t ω))
    (fun i => ((hf i).comp (hX ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (FourThresholdOccupationPath.process_measurable gamma a z beta (fun _ => 1) ω)

/-- The unfinished-cycle estimate is a consequence of literal path integrals
and the actual locally finite count, including all endpoint interventions. -/
theorem path_variation_bounds {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) (gamma a z beta : ℝ)
    (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) (ω : Ω) :
    Monotone (fun T => variation X gamma a z beta f cost T ω) ∧
      (∀ T, |netReward X gamma a z beta f cost T ω| ≤ variation X gamma a z beta f cost T ω) ∧
      ∀ s t, s ≤ t → |netReward X gamma a z beta f cost t ω - netReward X gamma a z beta f cost s ω| ≤
        variation X gamma a z beta f cost t ω - variation X gamma a z beta f cost s ω :=
  CountedOccupationVariation.bounds
    (fun T => path_rate_integrable hX gamma a z beta f hf T ω)
    (SwitchingCount.count_monotone
      (RelaxedFourThresholdPolicy.noAccumulation gamma a z beta (fun _ => 1) hgz haz hzb hX ω)) cost

/-- The genuine mean cycle length, with its positive-contact and entrance
formulas kept distinct; the scale primitive is never evaluated at zero. -/
def meanCycleLength (F gamma a z beta : ℝ) : ℝ :=
  if 0 < gamma then CanonicalEntryClock.entryJump F gamma a z beta
  else CanonicalEntranceClock.entryDuration F a beta

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F gamma a z beta : ℝ) (hF : 1 < F) (hz : 0 < z)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "X" => CIRConstructedProcess.Solution.process S
local notation "hX" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz

theorem netReward_measurable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (cost : ℝ) (T : ℝ≥0) : Measurable (netReward X gamma a z beta f cost T) := by
  have hτ (n : ℕ) (_ : 1 ≤ n) :=
    (FourThresholdPolicy.times_isStoppingTime gamma a z beta (fun _ => (1 : Fin 3))
      hX (S).continuous measurable_const n).measurable'
  have hι (n : ℕ) := (FourThresholdPolicy.labels_measurable_at gamma a z beta
    (fun _ => (1 : Fin 3)) hX (S).continuous measurable_const n).mono
      (FourThresholdPolicy.times_isStoppingTime gamma a z beta (fun _ => (1 : Fin 3))
        hX (S).continuous measurable_const n).measurableSpace_le le_rfl
  have hp := FourThresholdRewardPath.primitive_measurable gamma a z beta (fun _ => 1) f
    (measurable_const : Measurable (fun _ : Ω => T)) (S).measurable
    (fun i => (hf i).measurable) hτ hι
  have hn : Measurable (fun ω => (SwitchingCount.count
      (FourThresholdPolicy.times X gamma a z beta (fun _ => 1)) T ω : ℝ)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
      (SwitchingCount.measurable_count _ hτ T)
  convert hp.sub (hn.const_mul cost) using 1
  funext ω
  exact netReward_eq_primitive X gamma a z beta f cost T ω

/-- Both a positive lower exit and the unattainable zero entrance yield
genuine first-cycle L1 from the actual Green leg constructions. -/
theorem first_cycle_integrable (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (ha : 0 < a) (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) (cost : ℝ) :
    Integrable (marks X gamma a z beta f cost 1) μ := by
  rcases hg.eq_or_lt with hzero | hpos
  · subst gamma
    exact CIRBranchedEntranceMarks.integrable hBF hcont hnull F z beta hF hz hzb z a ha
      (sources f) (sources_continuous hf) (sources_integrable hi) 2 3 cost
  · exact CIRBranchedCycleMarkedMoments.integrable hBF hcont hnull F gamma z beta hF hpos hgz hzb
      z a hz ha (sources f) (sources_continuous hf) (sources_integrable hi) 2 3 cost

theorem clock_finite_state (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (ha : 0 < a) : ∀ᵐ ω ∂μ, ∀ n,
    CIRBranchedRegeneration.times X gamma z beta z a n ω ≠ ⊤ ∧
      X (clock X gamma a z beta n ω) ω = z := by
  rcases hg.eq_or_lt with hzero | hpos
  · subst gamma
    exact CIRBranchedEntranceMarks.all_finite_states hBF hcont hnull F z beta hF hz hzb z a ha
  · exact CIRBranchedRegeneration.all_finite_states hBF hcont hnull F gamma z beta z a
      hF hpos hgz hzb hz ha

theorem clock_mono (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (ha : 0 < a) : ∀ᵐ ω ∂μ, Monotone (fun n => clock X gamma a z beta n ω) := by
  filter_upwards [CIRBranchedClock.unbounded hBF hcont hnull F z hF hz
    gamma beta z a hg hgz hzb hz ha] with ω hω
  exact hω.1

theorem mean_duration_pos (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (ha : 0 < a) (f : Fin 3 → ℝ → ℝ) (cost : ℝ) :
    0 < ∫ ω, (marks X gamma a z beta f cost 1 ω).1 ∂μ := by
  change 0 < ∫ ω, StoppingTimeFiniteMean.realTime
    (CIRBranchedCycleTimes.returnTime X gamma z beta z a) ω - 0 ∂μ
  simp only [sub_zero]
  rcases hg.eq_or_lt with hzero | hpos
  · subst gamma
    exact CIRBranchedEntranceMarks.mean_duration_pos hBF hcont hnull F z beta hF hz hzb z a ha
  · exact CIRBranchedCycleMarkBounds.mean_duration_pos hBF hcont hnull F gamma z beta
      hF hpos hgz hzb z a hz ha

theorem marks_stopped_measurable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (cost : ℝ) (n : ℕ) :
    Measurable[(CIRBranchedRegeneration.times_stopping hX (S).continuous gamma z beta z a n).measurableSpace]
      (marks X gamma a z beta f cost n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
      exact CIRBranchedIndependentMarks.marks_stopped_measurable
        hBF hcont hnull F z hF hz gamma beta z a (sources f) (sources_continuous hf) 2 3 cost n

theorem marks_measurable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (cost : ℝ) (n : ℕ) : Measurable (marks X gamma a z beta f cost n) :=
  (marks_stopped_measurable hBF hcont hnull F gamma a z beta hF hz f hf cost n).mono
    (CIRBranchedRegeneration.times_stopping hX (S).continuous gamma z beta z a n).measurableSpace_le le_rfl

/-- Independence remains genuine after adding the deterministic zero entry. -/
theorem marks_independent (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (ha : 0 < a) (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) :
    iIndepFun (marks X gamma a z beta f cost) μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => CIRBranchedRegeneration.times_stopping hX (S).continuous gamma z beta z a n)
    (fun ω => CIRBranchedRegeneration.times_mono X gamma z beta z a ω)
    (marks_stopped_measurable hBF hcont hnull F gamma a z beta hF hz f hf cost)
  intro n
  exact CIRBranchedIndependentMarks.mark_indep_past hBF hcont hnull F z hF hz
    gamma beta z a hg hgz hzb hz ha (sources f) (sources_continuous hf) 2 3 cost n

theorem marks_identDistrib (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (ha : 0 < a) (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) (n : ℕ) :
    IdentDistrib (marks X gamma a z beta f cost (n + 1))
      (marks X gamma a z beta f cost 1) μ μ :=
  CIRBranchedIndependentMarks.marks_identDistrib hBF hcont hnull F z hF hz
    gamma beta z a hg hgz hzb hz ha (sources f) (sources_continuous hf) 2 3 cost n


theorem clock_unbounded (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (ha : 0 < a) : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < clock X gamma a z beta n ω := by
  filter_upwards [CIRBranchedClock.unbounded hBF hcont hnull F z hF hz
    gamma beta z a hg hgz hzb hz ha] with ω hω
  exact hω.2

theorem cycle_coordinates (hg : 0 ≤ gamma) (hgz : gamma < z)
    (ha : 0 < a) (haz : a < z) (hzb : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) :
    ∀ᵐ ω ∂μ, ∀ n,
      (marks X gamma a z beta f cost (n+1) ω).1 =
        (clock X gamma a z beta (n+1) ω : ℝ) - clock X gamma a z beta n ω ∧
      (marks X gamma a z beta f cost (n+1) ω).2.1 =
        netReward X gamma a z beta f cost (clock X gamma a z beta (n+1) ω) ω -
          netReward X gamma a z beta f cost (clock X gamma a z beta n ω) ω ∧
      (marks X gamma a z beta f cost (n+1) ω).2.2 =
        variation X gamma a z beta f cost (clock X gamma a z beta (n+1) ω) ω -
          variation X gamma a z beta f cost (clock X gamma a z beta n ω) ω := by
  filter_upwards [clock_finite_state hBF hcont hnull F gamma a z beta hF hz hg hgz hzb ha]
    with ω hω n
  have he := BranchedCyclePolicyRegeneration.fromMark_eq gamma a z beta hgz haz hzb
    (S).continuous f hf cost ((S).initial ω) (fun m => (hω m).1) n
  change _ = _ ∧ _ = _ ∧ _ = _
  simp only [netReward_eq_primitive, variation_eq_primitive]
  exact ⟨congrArg Prod.fst he, congrArg (fun q => q.2.1) he,
    congrArg (fun q => q.2.2) he⟩

theorem entry_coordinates (hgz : gamma < z) (haz : a < z) (hzb : z < beta)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) : ∀ᵐ ω ∂μ,
    (marks X gamma a z beta f cost 0 ω).1 = (clock X gamma a z beta 0 ω : ℝ) ∧
    (marks X gamma a z beta f cost 0 ω).2.2 =
      variation X gamma a z beta f cost (clock X gamma a z beta 0 ω) ω := by
  apply ae_of_all
  intro ω
  have hc := BranchedCyclePolicyRegeneration.count_zero gamma a z beta hgz haz hzb
    (S).continuous ((S).initial ω)
  simp only [variation_eq_primitive, marks, clock, CIRBranchedRegeneration.times,
    WithTop.untopD_coe, NNReal.coe_zero, Prod.fst_zero, Prod.snd_zero,
    FourThresholdRewardPath.primitive_zero, hc, Nat.cast_zero, mul_zero, add_zero, and_self]

/-- The original nonmirror policy has genuine finite-horizon L1 reward and
its expected average converges to its actual first-cycle ratio. The zero
entrance and both relative orders of gamma and a are included. -/
theorem expected_netReward_tendsto (hg : 0 ≤ gamma) (hgz : gamma < z)
    (ha : 0 < a) (haz : a < z) (hzb : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) (cost : ℝ) :
    (∀ T : ℝ≥0, Integrable (netReward X gamma a z beta f cost T) μ) ∧
    Tendsto (fun T : ℝ => (∫ ω, netReward X gamma a z beta f cost T.toNNReal ω ∂μ) / T)
      atTop (𝓝 ((∫ ω, (marks X gamma a z beta f cost 1 ω).2.1 ∂μ) /
        (∫ ω, (marks X gamma a z beta f cost 1 ω).1 ∂μ))) := by
  have hb := path_variation_bounds (S).continuous gamma a z beta hgz haz hzb f hf cost
  exact RegenerativeVariationRenewal.expected_reward_tendsto
    (marks_measurable hBF hcont hnull F gamma a z beta hF hz f hf cost)
    (marks_independent hBF hcont hnull F gamma a z beta hF hz hg hgz hzb ha f hf cost)
    (marks_identDistrib hBF hcont hnull F gamma a z beta hF hz hg hgz hzb ha f hf cost)
    (integrable_const 0)
    (first_cycle_integrable hBF hcont hnull F gamma a z beta hF hz hg hgz hzb ha f hf hi cost)
    (mean_duration_pos hBF hcont hnull F gamma a z beta hF hz hg hgz hzb ha f cost)
    (fun T => (netReward_measurable hBF hcont hnull F gamma a z beta hF hz f hf cost T).aestronglyMeasurable)
    (entry_coordinates hBF hcont hnull F gamma a z beta hF hz hgz haz hzb f cost)
    (cycle_coordinates hBF hcont hnull F gamma a z beta hF hz hg hgz ha haz hzb f hf cost)
    (clock_mono hBF hcont hnull F gamma a z beta hF hz hg hgz hzb ha)
    (ae_of_all _ fun ω => (hb ω).1) (ae_of_all _ fun ω => (hb ω).2)
    (clock_unbounded hBF hcont hnull F gamma a z beta hF hz hg hgz hzb ha)

/-- S4's actual renewal rate, with the first-cycle reward identity derived
from the analytic middle and outer biases rather than supplied as a premise. -/
theorem canonical_nonmirror_tendsto {eta cost r i j g b : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgz : gamma < z) (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    (∀ T : ℝ≥0, Integrable (netReward X gamma a z beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T) μ) ∧
    Tendsto (fun T : ℝ => (∫ ω, netReward X gamma a z beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T.toNNReal ω ∂μ) / T)
      atTop (𝓝 (g + (middle z - ActivePairBias.upperBias F eta r j g b z - cost) /
        (∫ ω, StoppingTimeFiniteMean.realTime
          (CIRBranchedCycleTimes.returnTime X gamma z beta z a) ω ∂μ))) := by
  let f := runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)
  have hv := expected_netReward_tendsto hBF hcont hnull F gamma a z beta hF hz
    hg hgz hb.lower_pos haz hzbeta f (runningReward_continuous _ _) (runningReward_integrable hF _ _) cost
  have hm := CanonicalCycleReward.nonmirror_expected_reward hBF hcont hnull F z hF hz
    hb R hg hgz haz hzb hzbeta hmiddle hgamma hbeta
  have hp := mean_duration_pos hBF hcont hnull F gamma a z beta hF hz hg hgz hzbeta hb.lower_pos f cost
  have hL : (∫ ω, (marks X gamma a z beta f cost 1 ω).1 ∂μ) =
      ∫ ω, StoppingTimeFiniteMean.realTime (CIRBranchedCycleTimes.returnTime X gamma z beta z a) ω ∂μ := by
    congr 1
    funext ω
    exact first_length_eq X gamma a z beta f cost ω
  have hY : (∫ ω, (marks X gamma a z beta f cost 1 ω).2.1 ∂μ) =
      ∫ ω, CanonicalCycleReward.nonmirrorNetReward X eta cost r i j gamma a z beta ω ∂μ := by
    congr 1
    funext ω
    exact first_running_mark_eq X eta cost r i j gamma a z beta ω
  rw [hL] at hp
  refine ⟨hv.1, ?_⟩
  convert hv.2 using 1
  rw [hY, hL, hm.2.2]
  congr 1
  field_simp


theorem mean_length_eq (hg : 0 ≤ gamma) (hgz : gamma < z)
    (ha : 0 < a) (haz : a < z) (hzb : z < beta) :
    (∫ ω, StoppingTimeFiniteMean.realTime
      (CIRBranchedCycleTimes.returnTime X gamma z beta z a) ω ∂μ) =
        meanCycleLength F gamma a z beta := by
  rcases hg.eq_or_lt with he | hp
  · have he' : gamma = 0 := he.symm
    subst gamma
    simpa only [meanCycleLength, lt_self_iff_false, ite_false] using
      (CIRBranchedEntranceCycle.nonmirror_mean hBF hcont hnull F z beta hF hz hzb a ha haz).2
  · simpa only [meanCycleLength, ite_eq_left hp] using
      (CIRBranchedCycleMeans.nonmirror_mean hBF hcont hnull F gamma z beta hF hp hgz hzb a ha haz).2

include hF in
theorem meanCycleLength_pos (hg : 0 ≤ gamma) (hgz : gamma < z)
    (ha : 0 < a) (haz : a < z) (hzb : z < beta) : 0 < meanCycleLength F gamma a z beta := by
  rcases hg.eq_or_lt with he | hp
  · have he' : gamma = 0 := he.symm
    subst gamma
    simpa only [meanCycleLength, lt_self_iff_false, ite_false] using
      CanonicalEntranceClock.entryDuration_pos hF ha (haz.trans hzb)
  · simpa only [meanCycleLength, ite_eq_left hp] using
      CanonicalEntryClock.entryJump_pos hF hp ha hgz haz hzb

/-- The canonical nonmirror policy realizes the analytic clock-corrected
value as an ordinary expected-average renewal limit, including gamma=0. -/
theorem canonical_nonmirror_rate {eta cost r i j g b : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgz : gamma < z) (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    (∀ T : ℝ≥0, Integrable (netReward X gamma a z beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T) μ) ∧
    Tendsto (fun T : ℝ => (∫ ω, netReward X gamma a z beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T.toNNReal ω ∂μ) / T)
      atTop (𝓝 (g + (middle z - ActivePairBias.upperBias F eta r j g b z - cost) /
        meanCycleLength F gamma a z beta)) := by
  have h := canonical_nonmirror_tendsto hBF hcont hnull F gamma a z beta hF hz hb R
    hg hgz haz hzb hzbeta hmiddle hgamma hbeta
  rwa [mean_length_eq hBF hcont hnull F gamma a z beta hF hz hg hgz hb.lower_pos haz hzbeta] at h

end Actual
end ItoPort.CIRBranchedPolicyRenewal
