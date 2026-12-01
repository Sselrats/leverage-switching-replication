import ItoPort.BranchedMirrorMarkRegeneration
import ItoPort.CIRBranchedPolicyRenewal

/-! # Expected renewal reward of the original mirror policy

The cumulative payoff uses the original mirror selector and every actual
closed-horizon intervention. Genuine repeated return marks, Green moments,
and a pathwise absolute-variation bound discharge all renewal hypotheses.
The inaccessible lower entrance at zero is included explicitly.
-/
noncomputable section
namespace ItoPort.CIRBranchedMirrorRenewal
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open RelaxedFourThresholdCyclePath
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*}

abbrev sources := BranchedMirrorMarkRegeneration.sources
abbrev runningReward := CIRBranchedPolicyRenewal.runningReward

theorem sources_continuous {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    ∀ i, Continuous (sources f i) := by
  intro i
  fin_cases i <;> apply hf

theorem sources_integrable {F : ℝ} {f : Fin 3 → ℝ → ℝ}
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    ∀ i, Integrable (sources f i) (GammaMeasure.law F) := by
  intro i
  fin_cases i <;> apply hi

def clock (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (CIRBranchedRegeneration.times X gamma z beta b z n ω).untopD 0

def marks (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) : ℕ → Ω → IIDDelayedRenewalReward.Mark
  | 0, _ => 0
  | n + 1, ω => CIRBranchedCycleMarkedMoments.fromMark X gamma z beta b z
      (sources f) 3 2 cost (CIRBranchedRegeneration.times X gamma z beta b z n) ω

def rate (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  f (BranchedMirrorPolicyPath.process X gamma z b beta t ω) (X t ω)

def netReward (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  CountedOccupationVariation.reward (fun t => rate X gamma z b beta f t ω)
    (fun t => SwitchingCount.count (mirrorTimes X gamma z b beta) t ω) cost T

def variation (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  CountedOccupationVariation.variation (fun t => rate X gamma z b beta f t ω)
    (fun t => SwitchingCount.count (mirrorTimes X gamma z b beta) t ω) cost T

theorem netReward_eq_primitive (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) :
    netReward X gamma z b beta f cost T ω =
      BranchedMirrorMarkRegeneration.primitive X gamma z b beta f T ω -
        cost * SwitchingCount.count (mirrorTimes X gamma z b beta) T ω := by
  rw [BranchedMirrorMarkRegeneration.primitive_eq_timeIntegral]
  rfl

theorem variation_eq_primitive (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (T : ℝ≥0) (ω : Ω) :
    variation X gamma z b beta f cost T ω =
      BranchedMirrorMarkRegeneration.primitive X gamma z b beta (fun i y => |f i y|) T ω +
        |cost| * SwitchingCount.count (mirrorTimes X gamma z b beta) T ω := by
  rw [BranchedMirrorMarkRegeneration.primitive_eq_timeIntegral]
  rfl

theorem first_running_mark_eq (X : ℝ≥0 → Ω → ℝ)
    (eta cost r i j gamma z b beta : ℝ) (ω : Ω) :
    (marks X gamma z b beta (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost 1 ω).2.1 =
      CanonicalCycleReward.mirrorNetReward X eta cost r i j gamma b z beta ω := by
  change CIRBranchedCycleMarkedMoments.fromReward X gamma z beta b z
    (sources (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j))) (fun _ => (0 : ℝ≥0)) ω -
    cost * CIRBranchedCycleMarkedMoments.branchCount
      (CIRBranchedCycleTimes.lowerEvent X gamma beta) 3 2 ω = _
  rw [CIRBranchedCycleMarkedMoments.fromReward_zero]
  unfold CanonicalCycleReward.mirrorNetReward
  dsimp only [sources, BranchedMirrorMarkRegeneration.sources, runningReward,
    CIRBranchedPolicyRenewal.runningReward, ControlMenuMonotonicity.tripleLevels,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  congr 1
  classical
  by_cases h : ω ∈ CIRBranchedCycleTimes.lowerEvent X gamma beta <;>
    simp [CIRBranchedCycleMarkedMoments.branchCount, h]

theorem first_length_eq (X : ℝ≥0 → Ω → ℝ) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) (ω : Ω) :
    (marks X gamma z b beta f cost 1 ω).1 =
      StoppingTimeFiniteMean.realTime (CIRBranchedCycleTimes.returnTime X gamma z beta b z) ω := by
  change _ - 0 = _
  exact sub_zero _

theorem path_rate_integrable {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) (gamma z b beta : ℝ)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => rate X gamma z b beta f t ω) (timeMeasure_T T) := by
  apply FiniteSwitchingIto.selected_integrable
    (fun i t => f i (X t ω))
    (fun i => ((hf i).comp (hX ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  exact (measurable_of_finite RelaxedFourThresholdPolicy.swapMode).comp
    (FourThresholdOccupationPath.process_measurable (-beta) (-b) (-z) (-gamma) (fun _ => 1) ω)

theorem path_variation_bounds {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) (gamma z b beta : ℝ)
    (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) (ω : Ω) :
    Monotone (fun T => variation X gamma z b beta f cost T ω) ∧
      (∀ T, |netReward X gamma z b beta f cost T ω| ≤ variation X gamma z b beta f cost T ω) ∧
      ∀ s t, s ≤ t → |netReward X gamma z b beta f cost t ω - netReward X gamma z b beta f cost s ω| ≤
        variation X gamma z b beta f cost t ω - variation X gamma z b beta f cost s ω :=
  CountedOccupationVariation.bounds
    (fun T => path_rate_integrable hX gamma z b beta f hf T ω)
    (SwitchingCount.count_monotone
      (RelaxedFourThresholdPolicy.noAccumulation (-beta) (-b) (-z) (-gamma) (fun _ => 1)
        (neg_lt_neg hzbeta) (neg_lt_neg hzb) (neg_lt_neg hgz) (fun ω => (hX ω).neg) ω)) cost

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F gamma z b beta : ℝ) (hF : 1 < F) (hz : 0 < z)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "X" => CIRConstructedProcess.Solution.process S
local notation "hX" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz

theorem netReward_measurable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (cost : ℝ) (T : ℝ≥0) : Measurable (netReward X gamma z b beta f cost T) := by
  let Y := fun t ω => -X t ω
  let q := fun i y => f (RelaxedFourThresholdPolicy.swapMode i) (-y)
  have hY : StronglyAdapted 𝓕 Y := (hX).neg
  have hYcont : ∀ ω, Continuous (fun t => Y t ω) := fun ω => (S).continuous ω |>.neg
  have hYmeas : Measurable (Function.uncurry Y) := (S).measurable.neg
  have hτ (n : ℕ) (_ : 1 ≤ n) :=
    (FourThresholdPolicy.times_isStoppingTime (-beta) (-b) (-z) (-gamma) (fun _ => (1 : Fin 3))
      hY hYcont measurable_const n).measurable'
  have hι (n : ℕ) := (FourThresholdPolicy.labels_measurable_at (-beta) (-b) (-z) (-gamma)
    (fun _ => (1 : Fin 3)) hY hYcont measurable_const n).mono
      (FourThresholdPolicy.times_isStoppingTime (-beta) (-b) (-z) (-gamma) (fun _ => (1 : Fin 3))
        hY hYcont measurable_const n).measurableSpace_le le_rfl
  have hp := FourThresholdRewardPath.primitive_measurable (-beta) (-b) (-z) (-gamma) (fun _ => 1) q
    (measurable_const : Measurable (fun _ : Ω => T)) hYmeas
    (fun i => ((hf _).comp continuous_neg).measurable) hτ hι
  have hn : Measurable (fun ω => (SwitchingCount.count (mirrorTimes X gamma z b beta) T ω : ℝ)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
      (SwitchingCount.measurable_count _ hτ T)
  convert hp.sub (hn.const_mul cost) using 1
  funext ω
  exact netReward_eq_primitive X gamma z b beta f cost T ω

/-- Both a positive lower exit and the unattainable zero entrance yield
genuine first-cycle L1 from the actual Green leg constructions. -/
theorem first_cycle_integrable (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (hb : 0 < b) (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) (cost : ℝ) :
    Integrable (marks X gamma z b beta f cost 1) μ := by
  rcases hg.eq_or_lt with hzero | hpos
  · subst gamma
    exact CIRBranchedEntranceMarks.integrable hBF hcont hnull F z beta hF hz hzb b z hz
      (sources f) (sources_continuous hf) (sources_integrable hi) 3 2 cost
  · exact CIRBranchedCycleMarkedMoments.integrable hBF hcont hnull F gamma z beta hF hpos hgz hzb
      b z hb hz (sources f) (sources_continuous hf) (sources_integrable hi) 3 2 cost

theorem clock_finite_state (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (hb : 0 < b) : ∀ᵐ ω ∂μ, ∀ n,
    CIRBranchedRegeneration.times X gamma z beta b z n ω ≠ ⊤ ∧
      X (clock X gamma z b beta n ω) ω = z := by
  rcases hg.eq_or_lt with hzero | hpos
  · subst gamma
    exact CIRBranchedEntranceMarks.all_finite_states hBF hcont hnull F z beta hF hz hzb b z hz
  · exact CIRBranchedRegeneration.all_finite_states hBF hcont hnull F gamma z beta b z
      hF hpos hgz hzb hb hz

theorem clock_mono (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (hb : 0 < b) : ∀ᵐ ω ∂μ, Monotone (fun n => clock X gamma z b beta n ω) := by
  filter_upwards [CIRBranchedClock.unbounded hBF hcont hnull F z hF hz
    gamma beta b z hg hgz hzb hb hz] with ω hω
  exact hω.1

theorem mean_duration_pos (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (hb : 0 < b) (f : Fin 3 → ℝ → ℝ) (cost : ℝ) :
    0 < ∫ ω, (marks X gamma z b beta f cost 1 ω).1 ∂μ := by
  change 0 < ∫ ω, StoppingTimeFiniteMean.realTime
    (CIRBranchedCycleTimes.returnTime X gamma z beta b z) ω - 0 ∂μ
  simp only [sub_zero]
  rcases hg.eq_or_lt with hzero | hpos
  · subst gamma
    exact CIRBranchedEntranceMarks.mean_duration_pos hBF hcont hnull F z beta hF hz hzb b z hz
  · exact CIRBranchedCycleMarkBounds.mean_duration_pos hBF hcont hnull F gamma z beta
      hF hpos hgz hzb b z hb hz

theorem marks_stopped_measurable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (cost : ℝ) (n : ℕ) :
    Measurable[(CIRBranchedRegeneration.times_stopping hX (S).continuous gamma z beta b z n).measurableSpace]
      (marks X gamma z b beta f cost n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
      exact CIRBranchedIndependentMarks.marks_stopped_measurable
        hBF hcont hnull F z hF hz gamma beta b z (sources f) (sources_continuous hf) 3 2 cost n

theorem marks_measurable (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (cost : ℝ) (n : ℕ) : Measurable (marks X gamma z b beta f cost n) :=
  (marks_stopped_measurable hBF hcont hnull F gamma z b beta hF hz f hf cost n).mono
    (CIRBranchedRegeneration.times_stopping hX (S).continuous gamma z beta b z n).measurableSpace_le le_rfl

/-- Independence remains genuine after adding the deterministic zero entry. -/
theorem marks_independent (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (hb : 0 < b) (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) :
    iIndepFun (marks X gamma z b beta f cost) μ := by
  apply StoppedMarkIndependence.iIndepFun_of_indep_past
    (fun n => CIRBranchedRegeneration.times_stopping hX (S).continuous gamma z beta b z n)
    (fun ω => CIRBranchedRegeneration.times_mono X gamma z beta b z ω)
    (marks_stopped_measurable hBF hcont hnull F gamma z b beta hF hz f hf cost)
  intro n
  exact CIRBranchedIndependentMarks.mark_indep_past hBF hcont hnull F z hF hz
    gamma beta b z hg hgz hzb hb hz (sources f) (sources_continuous hf) 3 2 cost n

theorem marks_identDistrib (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (hb : 0 < b) (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) (n : ℕ) :
    IdentDistrib (marks X gamma z b beta f cost (n + 1))
      (marks X gamma z b beta f cost 1) μ μ :=
  CIRBranchedIndependentMarks.marks_identDistrib hBF hcont hnull F z hF hz
    gamma beta b z hg hgz hzb hb hz (sources f) (sources_continuous hf) 3 2 cost n


theorem clock_unbounded (hg : 0 ≤ gamma) (hgz : gamma < z) (hzb : z < beta)
    (hb : 0 < b) : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < clock X gamma z b beta n ω := by
  filter_upwards [CIRBranchedClock.unbounded hBF hcont hnull F z hF hz
    gamma beta b z hg hgz hzb hb hz] with ω hω
  exact hω.2

theorem cycle_coordinates (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < b) (hzbeta : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (cost : ℝ) :
    ∀ᵐ ω ∂μ, ∀ n,
      (marks X gamma z b beta f cost (n+1) ω).1 =
        (clock X gamma z b beta (n+1) ω : ℝ) - clock X gamma z b beta n ω ∧
      (marks X gamma z b beta f cost (n+1) ω).2.1 =
        netReward X gamma z b beta f cost (clock X gamma z b beta (n+1) ω) ω -
          netReward X gamma z b beta f cost (clock X gamma z b beta n ω) ω ∧
      (marks X gamma z b beta f cost (n+1) ω).2.2 =
        variation X gamma z b beta f cost (clock X gamma z b beta (n+1) ω) ω -
          variation X gamma z b beta f cost (clock X gamma z b beta n ω) ω := by
  filter_upwards [clock_finite_state hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb)]
    with ω hω n
  have he := BranchedMirrorMarkRegeneration.cycle_mark gamma z b beta f cost hgz hzb hzbeta
    (S).continuous hf ((S).initial ω) (fun m => (hω m).1) n
  have hL := congrArg Prod.fst he
  have hY := congrArg (fun q => q.2.1) he
  have hV := congrArg (fun q => q.2.2) he
  refine ⟨hL, ?_, ?_⟩
  · simp only [netReward_eq_primitive]
    change (CIRBranchedCycleMarkedMoments.fromMark _ _ _ _ _ _ _ _ _ _ _ ω).2.1 = _
    rw [hY]
    simp only [clock]
    ring
  · simp only [variation_eq_primitive]
    change (CIRBranchedCycleMarkedMoments.fromMark _ _ _ _ _ _ _ _ _ _ _ ω).2.2 = _
    rw [hV]
    simp only [clock]
    ring

theorem entry_coordinates (hgz : gamma < z) (hzb : z < b) (hzbeta : z < beta)
    (f : Fin 3 → ℝ → ℝ) (cost : ℝ) : ∀ᵐ ω ∂μ,
    (marks X gamma z b beta f cost 0 ω).1 = (clock X gamma z b beta 0 ω : ℝ) ∧
    (marks X gamma z b beta f cost 0 ω).2.2 =
      variation X gamma z b beta f cost (clock X gamma z b beta 0 ω) ω := by
  apply ae_of_all
  intro ω
  have hc := BranchedMirrorPolicyRegeneration.count_zero gamma z b beta hgz hzb hzbeta
    (S).continuous ((S).initial ω)
  simp only [variation_eq_primitive, marks, clock, CIRBranchedRegeneration.times,
    WithTop.untopD_coe, NNReal.coe_zero, Prod.fst_zero, Prod.snd_zero,
    BranchedMirrorMarkRegeneration.primitive_zero, hc, Nat.cast_zero, mul_zero, add_zero, and_self]

/-- The original mirror policy has genuine finite-horizon L1 payoff and an
expected renewal limit, including the inaccessible lower entrance gamma=0. -/
theorem expected_netReward_tendsto (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < b) (hzbeta : z < beta)
    (f : Fin 3 → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) (cost : ℝ) :
    (∀ T : ℝ≥0, Integrable (netReward X gamma z b beta f cost T) μ) ∧
    Tendsto (fun T : ℝ => (∫ ω, netReward X gamma z b beta f cost T.toNNReal ω ∂μ) / T)
      atTop (𝓝 ((∫ ω, (marks X gamma z b beta f cost 1 ω).2.1 ∂μ) /
        (∫ ω, (marks X gamma z b beta f cost 1 ω).1 ∂μ))) := by
  have hb := path_variation_bounds (S).continuous gamma z b beta hgz hzb hzbeta f hf cost
  exact RegenerativeVariationRenewal.expected_reward_tendsto
    (marks_measurable hBF hcont hnull F gamma z b beta hF hz f hf cost)
    (marks_independent hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb) f hf cost)
    (marks_identDistrib hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb) f hf cost)
    (integrable_const 0)
    (first_cycle_integrable hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb) f hf hi cost)
    (mean_duration_pos hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb) f cost)
    (fun T => (netReward_measurable hBF hcont hnull F gamma z b beta hF hz f hf cost T).aestronglyMeasurable)
    (entry_coordinates hBF hcont hnull F gamma z b beta hF hz hgz hzb hzbeta f cost)
    (cycle_coordinates hBF hcont hnull F gamma z b beta hF hz hg hgz hzb hzbeta f hf cost)
    (clock_mono hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb))
    (ae_of_all _ fun ω => (hb ω).1) (ae_of_all _ fun ω => (hb ω).2)
    (clock_unbounded hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb))

/-- Actual mirror renewal realizes the analytically calibrated excess reward;
no expected reward identity or renewal conclusion is an input. -/
theorem canonical_mirror_tendsto {eta cost r i j g a : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgz : gamma < z) (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    (∀ T : ℝ≥0, Integrable (netReward X gamma z b beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T) μ) ∧
    Tendsto (fun T : ℝ => (∫ ω, netReward X gamma z b beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T.toNNReal ω ∂μ) / T)
      atTop (𝓝 (g + (middle z - ActivePairBias.lowerBias F eta cost r j g a z - cost) /
        (∫ ω, StoppingTimeFiniteMean.realTime
          (CIRBranchedCycleTimes.returnTime X gamma z beta b z) ω ∂μ))) := by
  let f := runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)
  have hv := expected_netReward_tendsto hBF hcont hnull F gamma z b beta hF hz hg hgz hzb hzbeta
    f (CIRBranchedPolicyRenewal.runningReward_continuous _ _)
    (CIRBranchedPolicyRenewal.runningReward_integrable hF _ _) cost
  have hm := CanonicalCycleReward.mirror_expected_reward hBF hcont hnull F z hF hz
    hb R hg hgz haz hzb hzbeta hmiddle hgamma hbeta
  have hp := mean_duration_pos hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta (hz.trans hzb) f cost
  have hL : (∫ ω, (marks X gamma z b beta f cost 1 ω).1 ∂μ) =
      ∫ ω, StoppingTimeFiniteMean.realTime (CIRBranchedCycleTimes.returnTime X gamma z beta b z) ω ∂μ := by
    congr 1
    funext ω
    exact first_length_eq X gamma z b beta f cost ω
  have hY : (∫ ω, (marks X gamma z b beta f cost 1 ω).2.1 ∂μ) =
      ∫ ω, CanonicalCycleReward.mirrorNetReward X eta cost r i j gamma b z beta ω ∂μ := by
    congr 1
    funext ω
    exact first_running_mark_eq X eta cost r i j gamma z b beta ω
  rw [hL] at hp
  refine ⟨hv.1, ?_⟩
  convert hv.2 using 1
  rw [hY, hL, hm.2.2]
  congr 1
  field_simp

/-- Actual mean length equals the analytic clock, in both boundary regimes. -/
theorem mean_length_eq (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < b) (hzbeta : z < beta) :
    (∫ ω, StoppingTimeFiniteMean.realTime
      (CIRBranchedCycleTimes.returnTime X gamma z beta b z) ω ∂μ) =
        CanonicalMirrorClock.entryJump F gamma z b beta := by
  rcases hg.eq_or_lt with he | hp
  · have he' : gamma = 0 := he.symm
    subst gamma
    exact (CIRBranchedEntranceCycle.mirror_mean hBF hcont hnull F z beta hF hz hzbeta b).2
  · exact (CIRBranchedCycleMeans.mirror_mean hBF hcont hnull F gamma z beta hF hp hgz hzbeta b hzb).2

include hBF hcont hnull hF hz in
theorem entryJump_pos (hg : 0 ≤ gamma) (hgz : gamma < z)
    (hzb : z < b) (hzbeta : z < beta) : 0 < CanonicalMirrorClock.entryJump F gamma z b beta := by
  have hp := mean_duration_pos hBF hcont hnull F gamma z b beta hF hz hg hgz hzbeta
    (hz.trans hzb) (fun _ _ => 0) 0
  simp only [first_length_eq] at hp
  rwa [mean_length_eq hBF hcont hnull F gamma z b beta hF hz hg hgz hzb hzbeta] at hp

/-- S4's mirror renewal rate for the literal original policy. Gamma=0 uses
E(beta)-E(z); positive gamma uses the stated scale-product clock. -/
theorem canonical_mirror_rate {eta cost r i j g a : ℝ} {middle : ℝ → ℝ}
    (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 ≤ gamma) (hgz : gamma < z) (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    (∀ T : ℝ≥0, Integrable (netReward X gamma z b beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T) μ) ∧
    Tendsto (fun T : ℝ => (∫ ω, netReward X gamma z b beta
      (runningReward eta (ControlMenuMonotonicity.tripleLevels r i j)) cost T.toNNReal ω ∂μ) / T)
      atTop (𝓝 (g + (middle z - ActivePairBias.lowerBias F eta cost r j g a z - cost) /
        CanonicalMirrorClock.entryJump F gamma z b beta)) := by
  have h := canonical_mirror_tendsto hBF hcont hnull F gamma z b beta hF hz hb R
    hg hgz haz hzb hzbeta hmiddle hgamma hbeta
  rwa [mean_length_eq hBF hcont hnull F gamma z b beta hF hz hg hgz hzb hzbeta] at h

end Actual
end ItoPort.CIRBranchedMirrorRenewal
