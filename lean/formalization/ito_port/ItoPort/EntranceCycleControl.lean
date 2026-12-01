import ItoPort.EntranceCycleCertificate
import ItoPort.CanonicalEntranceImprovement
import ItoPort.CanonicalDeletionCriterion
import ItoPort.CIRPeriodicCycleMarks

/-! Actual stochastic interpretation of the certified entrance example.
The explicit relaxed policy has gain 2.21+delta/J, and the literal positive
three-leg hitting cycle z -> beta -> a -> z has expected duration J.
All probabilistic assertions are consequences, not numerical premises. -/
noncomputable section
namespace ItoPort.EntranceCycleControl
open Switching MeasureTheory ProbabilityTheory Filter Set
open CanonicalEntranceExample EntranceCycleData EntranceCycleCertificate
open scoped NNReal ENNReal Topology BigOperators

private theorem band : ActivePairHuber.Band 2 (21/10) cost 1 3 (221/100) lower upper := by
  have h := CanonicalDeletionCriterion.canonicalBand (by norm_num : (1:ℝ)<2)
    cost_pos (by norm_num) (by norm_num) outer_active
  rwa [outer_value] at h

private theorem regularity : Nonempty (CanonicalDeletionVerification.MiddleRegularity 2 middle) := by
  obtain ⟨R,_⟩ := CanonicalDeletionCriterion.exists_middleRegularity
    (by norm_num : (1:ℝ)<2) cost_pos (by norm_num) (by norm_num) (by norm_num)
    outer_active left_pair_gap
  exact ⟨R⟩

private theorem middle_generator (W : Specification) {y : ℝ} (hy : 0 < y) (hyb : y < W.D.beta) :
    GeneratorIdentity.generator 2 middle y + GeneratorIdentity.reward (21/10) 2 y = 221/100 := by
  have h := W.interior_generator y (by rw [gamma_zero W]; exact hy) hyb
  rwa [outer_value] at h

private theorem middle_contact (W : Specification) : middle W.D.beta =
    ActivePairBias.lowerBias 2 (21/10) cost 1 3 (221/100) lower W.D.beta - cost := by
  have h := W.right_contact W.D.beta W.beta_pos le_rfl
  unfold CanonicalObstacleShape.lower at h
  rwa [outer_value] at h

/-- The upper outer bias is the smaller one at the chosen entry, so the
printed selection s=3 is derived from the actual biases. -/
theorem selected_high_bias (W : Specification) :
    ActivePairBias.upperBias 2 (21/10) 1 3 (221/100) upper entry <
      ActivePairBias.lowerBias 2 (21/10) cost 1 3 (221/100) lower entry := by
  have hg := geometry W
  have heU : ActivePairBias.upperBias 2 (21/10) 1 3 (221/100) upper entry =
      (41/100)*ThreeLevelDuration.thetaIntegral entry-(9/2)*entry := by
    have heq : ActivePairBias.upperBias 2 (21/10) 1 3 (221/100) upper entry =
        ∫ y in (0:ℝ)..entry, ActivePairBias.entranceSlope 2 (21/10) 3 (221/100) y := by
      apply intervalIntegral.integral_congr
      intro y hy
      exact ite_eq_left (((uIcc_of_le (by norm_num [entry] : (0:ℝ)≤entry) ▸ hy).2).trans hg.2.2.1.le)
    rw [heq]
    simp only [ActivePairBias.entranceSlope]
    rw [intervalIntegral.integral_sub
      (((ThetaKernel.theta_continuous (by norm_num : (1:ℝ)<2)).const_mul _).intervalIntegrable 0 entry)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
    norm_num [PairCost.meanReward,ThreeLevelDuration.thetaIntegral,smul_eq_mul]
    ring
  have hr := (PairPremiumRegularity.roots_spec (by norm_num : (1:ℝ)<2) cost_pos
    (by norm_num) (by norm_num) outer_active).2.2.2.1
  rw [outer_value] at hr
  have heL := ShapeTwoEntranceHeight.primitive_eq hg.1 hg.2.1.le hr
  have hdown : GreenPoisson.downward 2 lower entry ≤ GreenPoisson.downward 2 lower W.D.beta := by
    apply intervalIntegral.integral_mono_interval le_rfl hg.2.1.le hg.2.2.2.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact (GreenPoisson.downwardDensity_pos (by norm_num : (1:ℝ)<2) (hg.1.trans hy.1)).le
    · exact GreenPoisson.downwardDensity_intervalIntegrable (by norm_num) hg.1
        (hg.1.trans (hg.2.1.trans hg.2.2.2))
  have hp := primitive_bounds W
  have hze := theta_entry_hi
  have ha := roots_fine.1.2
  rw [heU,ActivePairBias.lowerBias,heL]
  norm_num [PairCost.meanReward,entry,aHi] at hze ha hdown ⊢
  linarith [cost_fine.2,hp.1.1,hp.2.2.2]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (x : ℝ) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx
local notation "levels" => ControlMenuMonotonicity.tripleLevels 1 2 3

def policy (W : Specification) (initial : Fin 3) : CIRSwitchingControl.Policy (μ:=μ) 𝓕 initial :=
  CanonicalEntranceImprovement.initializedPolicy
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull 2 x (by norm_num) hx
    (geometry W).1 (geometry W).2.1 (geometry W).2.2.2 initial

theorem policy_gain (W : Specification) (initial : Fin 3) :
    (∀ T : ℝ≥0, Integrable (fun ω =>
      (SwitchingCount.count (policy hBF hcont hnull x hx W initial).times T ω : ℝ)) μ) ∧
    Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S levels (fun _ => 0) (21/10)
      cost cost_pos.le (policy hBF hcont hnull x hx W initial) t.toNNReal / (t:EReal))
      atTop (𝓝 (((221/100:ℝ)+delta/duration W : ℝ):EReal)) ∧
    CIRSwitchingControl.gain S levels (fun _ => 0) (21/10) cost cost_pos.le
      (policy hBF hcont hnull x hx W initial) = (((221/100:ℝ)+delta/duration W : ℝ):EReal) := by
  obtain ⟨R⟩ := regularity
  exact CanonicalEntranceImprovement.initialized_policy_gain
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull 2 x (by norm_num) hx band R
    (geometry W).2.1 (geometry W).2.2.1 (geometry W).2.2.2
    (fun y hy hyb => middle_generator W hy hyb) (middle_contact W) initial

theorem policy_gain_bounds (W : Specification) (initial : Fin 3) :
    (((221/100:ℝ)+26473/10000000:ℝ):EReal) <
      CIRSwitchingControl.gain S levels (fun _=>0) (21/10) cost cost_pos.le
        (policy hBF hcont hnull x hx W initial) ∧
    CIRSwitchingControl.gain S levels (fun _=>0) (21/10) cost cost_pos.le
        (policy hBF hcont hnull x hx W initial) <
      (((221/100:ℝ)+13237/5000000:ℝ):EReal) := by
  rw [(policy_gain hBF hcont hnull x hx W initial).2.2]
  constructor
  · have h : (221/100:ℝ)+26473/10000000 < 221/100+delta/duration W := by
      linarith [(gain_increment_bounds W).1]
    exact_mod_cast h
  · have h : (221/100:ℝ)+delta/duration W < 221/100+13237/5000000 := by
      linarith [(gain_increment_bounds W).2]
    exact_mod_cast h

/-- Every initial label has a strictly larger actual full value than the
outer pair's actual value 2.21. -/
theorem value_strict (W : Specification) (initial : Fin 3) :
    ((221/100:ℝ):EReal) < CIRSwitchingControl.value S levels (fun _=>0) (21/10)
      cost cost_pos.le 𝓕 initial := by
  obtain ⟨R⟩ := regularity
  exact CanonicalEntranceImprovement.value_strict_all_initial
    (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull 2 x (by norm_num) hx band R
    (geometry W).2.1 (geometry W).2.2.1 (geometry W).2.2.2
    (fun y hy hyb => middle_generator W hy hyb) (middle_contact W)
    (by change 0<delta; linarith [delta_bounds W]) initial

/-- Parameter-only existence of the actual improving policy, retaining
its expected-average limit and finite expected intervention counts. -/
theorem exists_improving_policy (initial : Fin 3) :
    ∃ p : CIRSwitchingControl.Policy (μ:=μ) 𝓕 initial, ∃ g : ℝ,
      (221/100:ℝ)+26473/10000000 < g ∧ g < 221/100+13237/5000000 ∧
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S levels (fun _=>0) (21/10)
        cost cost_pos.le p t.toNNReal / (t:EReal)) atTop (𝓝 (g:EReal)) ∧
      CIRSwitchingControl.gain S levels (fun _=>0) (21/10) cost cost_pos.le p = (g:EReal) := by
  obtain ⟨W,_⟩ := exists_zero_entrance
  have hp := policy_gain hBF hcont hnull x hx W initial
  refine ⟨policy hBF hcont hnull x hx W initial, 221/100+delta/duration W,
    ?_, ?_, hp.1, hp.2.1, hp.2.2⟩
  · linarith [(gain_increment_bounds W).1]
  · linarith [(gain_increment_bounds W).2]

theorem value_strict_unconditional (initial : Fin 3) :
    ((221/100:ℝ):EReal) < CIRSwitchingControl.value S levels (fun _=>0) (21/10)
      cost cost_pos.le 𝓕 initial := by
  obtain ⟨W,_⟩ := exists_zero_entrance
  exact value_strict hBF hcont hnull x hx W initial

/-- The physical states in the printed rotation: middle entry, upper
contact, lower outer contact. This is a state list, not a leverage menu. -/
def cycleLevels (W : Specification) : Fin 3 → ℝ := ![entry, W.D.beta, lower]

private theorem cycleLevels_pos (W : Specification) : ∀ i, 0 < cycleLevels W i := by
  intro i
  fin_cases i
  · norm_num [cycleLevels,entry]
  · exact W.beta_pos
  · exact (geometry W).1

/-- Literal duration of the first complete actual sequential hitting cycle,
after the retained first entry hit. -/
def cycleDuration (W : Specification) (ω : Ω) : ℝ :=
  (CIRPeriodicCycleMarks.cycles hBF hcont hnull 2 x (by norm_num) hx
    (by norm_num : 0<3) (cycleLevels W) (fun _=>0) (fun _ _=>0) 1 ω).1

/-- The duration is exactly the elapsed time between the first and next
entry hits of the original state path. -/
theorem cycleDuration_eq_return (W : Specification) (ω : Ω) :
    cycleDuration hBF hcont hnull x hx W ω =
      StoppingTimeFiniteMean.realTime (ThresholdHittingPolicy.times (S).process
        (CIRPeriodicCycleMarks.targets (by norm_num : 0<3) (cycleLevels W)) 4) ω -
      StoppingTimeFiniteMean.realTime (ThresholdHittingPolicy.times (S).process
        (CIRPeriodicCycleMarks.targets (by norm_num : 0<3) (cycleLevels W)) 1) ω := by
  exact CIRPeriodicCycleMarks.cycle_length_eq hBF hcont hnull 2 x (by norm_num) hx
    (by norm_num : 0<3) (cycleLevels W) (fun _=>0) (fun _ _=>0) 0 ω

theorem cycleDuration_integrable (W : Specification) :
    Integrable (cycleDuration hBF hcont hnull x hx W) μ :=
  (CIRPeriodicCycleMarks.cycles_integrable hBF hcont hnull 2 x (by norm_num) hx
    (by norm_num : 0<3) (cycleLevels W) (fun _=>0) (fun _ _=>0)
    (cycleLevels_pos W) continuous_const (fun _=>continuous_const)
    (integrable_zero _ _ _) (fun _=>integrable_zero _ _ _) 1).fst

theorem mean_cycleDuration (W : Specification) :
    (∫ ω, cycleDuration hBF hcont hnull x hx W ω ∂μ) = duration W := by
  have h := (CIRPeriodicCycleMarks.cycle_means hBF hcont hnull 2 x (by norm_num) hx
    (by norm_num : 0<3) (cycleLevels W) (fun _=>0) (fun _ _=>0)
    (cycleLevels_pos W) continuous_const (fun _=>continuous_const)
    (integrable_zero _ _ _) (fun _=>integrable_zero _ _ _)).1
  change (∫ ω, cycleDuration hBF hcont hnull x hx W ω ∂μ) = _ at h
  have hg := geometry W
  have hab := hg.2.1.trans hg.2.2.2
  norm_num [Fin.sum_univ_succ,cycleLevels,CIRPeriodicCycleMarks.slot] at h
  simp only [ActualCIRHittingMean.greenMean,ite_eq_left hg.2.2.2.le,
    ite_eq_right (not_le.mpr hab),ite_eq_left hg.2.1.le] at h
  rw [duration,ContactArea.E_sub_eq_duration (by norm_num) hg.1 (hg.1.trans hab)]
  rw [h]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (GreenPoisson.upwardDensity_intervalIntegrable (by norm_num : (1:ℝ)<2) hg.1
      (by norm_num [entry] : (0:ℝ)<entry))
    (GreenPoisson.upwardDensity_intervalIntegrable (by norm_num : (1:ℝ)<2)
      (by norm_num [entry] : (0:ℝ)<entry) (hg.1.trans hab))
  -- The length part is equivalently the reciprocal-flux integral.
  have he : GreenPoisson.upward 2 W.D.beta lower + GreenPoisson.downward 2 lower W.D.beta =
      CycleNumerator.duration 2 lower W.D.beta := by
    unfold GreenPoisson.upward GreenPoisson.downward CycleNumerator.duration
    rw [← intervalIntegral.integral_add
      (GreenPoisson.upwardDensity_intervalIntegrable (by norm_num) hg.1 (hg.1.trans hab))
      (GreenPoisson.downwardDensity_intervalIntegrable (by norm_num) hg.1 (hg.1.trans hab))]
    apply intervalIntegral.integral_congr
    intro y hy
    simp only [GreenPoisson.upwardDensity,GreenPoisson.downwardDensity]
    change _ = (GreenPoisson.flux 2 y)⁻¹
    ring
  change GreenPoisson.upward 2 entry lower + GreenPoisson.upward 2 W.D.beta entry =
    GreenPoisson.upward 2 W.D.beta lower at hadd
  linarith

theorem mean_cycleDuration_bounds (W : Specification) :
    481416287/5000000 < (∫ ω, cycleDuration hBF hcont hnull x hx W ω ∂μ) ∧
    (∫ ω, cycleDuration hBF hcont hnull x hx W ω ∂μ) < 38513303/400000 := by
  rw [mean_cycleDuration]
  exact duration_bounds W
end ItoPort.EntranceCycleControl
