import ItoPort.CanonicalMirrorClock
import ItoPort.CanonicalPolicyCalibration
import ItoPort.CanonicalImprovementVerification

/-!
# Actual improvement through the mirror entry policy

The original CIR state, actual relaxed mirror hitting policy and proved clock
discharge every holding and jump identification in the corrected-bias theorem.
Finite expected counts and the long-run gain are conclusions. Positive and
zero lower contacts are handled together; no switch at zero is assumed.

The analytic middle regularity, continuation equation, contact values and
strict entry excess remain explicit inputs. The canonical majorant supplies
these in the final necessity consumer.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CanonicalMirrorImprovement
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "hX" => CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx

/-- The genuine relaxed mirror policy in the supplied Brownian filtration. -/
def policy (gamma z b beta : ℝ) (ho : CanonicalMirrorClock.Ordered gamma z b beta) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕
      (RelaxedFourThresholdPolicy.swapMode (FourThresholdPolicy.initialMode (-b) (-x))) :=
  RelaxedFourThresholdPolicy.mirrorPolicy gamma z b beta ho.gamma_lt_entry
    ho.entry_lt_upper ho.entry_lt_exit X hX (S).continuous x

variable {eta cost r i j g a b gamma beta z delta : ℝ} {middle : ℝ → ℝ}
  (hb : ActivePairHuber.Band F eta cost r j g a b)
  (R : CanonicalDeletionVerification.MiddleRegularity F middle)
  (ho : CanonicalMirrorClock.Ordered gamma z b beta) (haz : a < z)
  (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
    GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
  (hgamma : 0 < gamma → middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
  (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost)
  (hentry : middle z - ActivePairBias.lowerBias F eta cost r j g a z = cost + delta)

local notation "P" => policy hBF hBmeas hBcont hnull F x hF hx gamma z b beta ho
local notation "U" => CanonicalDeletionVerification.bias F eta cost r j g a b middle
local notation "W" => CanonicalMirrorClock.bias F gamma z b beta
local notation "J" => CanonicalMirrorClock.entryJump F gamma z b beta
local notation "levels" => ControlMenuMonotonicity.tripleLevels r i j

include hb haz hmiddle hgamma hbeta hentry in
/-- All four stochastic calibration events follow from literal policy geometry
and the actual analytic clock. There is no assumed count or gain identity. -/
theorem calibration :
    CanonicalImprovementVerification.Calibration (u := U) (w := W)
      hBF hBmeas hBcont F x hF hx P 1 levels (fun _ => 0) eta g cost delta J := by
  have hh (t : ℝ≥0) (ω : Ω) :
      RelaxedFourThresholdPolicy.MirrorContinuationOpen gamma z b beta
        ((P).process t ω) (X t ω) :=
    RelaxedFourThresholdPolicy.mirrorPolicy_holding gamma z b beta
      ho.gamma_lt_entry ho.entry_lt_upper ho.entry_lt_exit X hX (S).continuous x (S).initial t ω
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    apply ae_of_all
    intro w
    have he := CanonicalPolicyCalibration.mirror_generator_eq_of_holding hb haz hmiddle
      ((S).positive w.1 w.2) (hh w.1 w.2)
    change GeneratorIdentity.generator F (U ((P).process w.1 w.2)) (X w.1 w.2) +
      GeneratorIdentity.reward eta (levels ((P).process w.1 w.2)) (X w.1 w.2) = g at he
    convert he using 1
    unfold SwitchingRewardIntegrability.rewardRate OccupationPremium.reward GeneratorIdentity.reward
    simp only [Function.id_def, sub_zero]
    ring
  · intro T
    exact ae_of_all _ (fun w => CanonicalMirrorClock.generator_eq_of_open_holding hF ho
      ((S).positive w.1 w.2) (hh w.1 w.2))
  · exact ae_of_all _ (CanonicalPolicyCalibration.mirror_policy_jump_law
      X hX (S).continuous (S).positive x ho.gamma_lt_entry ho.entry_lt_upper ho.entry_lt_exit
      U (fun l => cost + if l = 1 then delta else 0)
      (fun _ _ _ hy ht => CanonicalPolicyCalibration.mirror_jump_eq_of_transition hb
        hgamma hbeta hentry hy ht))
  · exact ae_of_all _ (CanonicalPolicyCalibration.mirror_policy_jump_law
      X hX (S).continuous (S).positive x ho.gamma_lt_entry ho.entry_lt_upper ho.entry_lt_exit
      W (fun l => if l = 1 then J else 0)
      (fun _ _ _ hy ht => CanonicalMirrorClock.jump_eq_of_transition hF ho hy ht))

include R haz hmiddle hgamma hbeta hentry in
/-- Actual finite-count integrability, normalized expected gain convergence and
the full liminf gain are all derived by clock correction and finite Itô. -/
theorem count_integrable_and_gain :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count (P).times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain (S) levels (fun _ => 0)
        eta cost hb.cost_pos.le P t.toNNReal / (t : EReal)) atTop
          (𝓝 ((g + delta / J : ℝ) : EReal)) ∧
      CIRSwitchingControl.gain (S) levels (fun _ => 0) eta cost hb.cost_pos.le P =
        ((g + delta / J : ℝ) : EReal) := by
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  obtain ⟨Rw⟩ := CanonicalMirrorClock.bias_regularity hF ho
  exact CanonicalImprovementVerification.gain_eq_of_clock hBF hBmeas hBcont hnull F x hF hx P
    Ru Rw (CanonicalDeletionVerification.bias_measurable hb R)
    (fun k => (CanonicalMirrorClock.bias_C1 hF ho.entry_pos k).continuous.measurable)
    1 levels (fun _ => 0) eta g cost delta J hb.cost_pos (CanonicalMirrorClock.entryJump_pos hF ho)
    (calibration hBF hBmeas hBcont hnull F x hF hx hb ho haz hmiddle hgamma hbeta hentry)

include hnull R ho haz hmiddle hgamma hbeta hentry in
/-- The actual full-menu value strictly improves on the outer gain for every
prescribed initial label whenever the literal middle-entry excess is positive. -/
theorem value_strict_all_initial_of_delta (hdelta : 0 < delta) (initial : Fin 3) :
    (g : EReal) < CIRSwitchingControl.value (S) levels (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial := by
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  obtain ⟨Rw⟩ := CanonicalMirrorClock.bias_regularity hF ho
  exact CanonicalImprovementVerification.value_strict_all_initial hBF hBmeas hBcont hnull F x hF hx P
    Ru Rw (CanonicalDeletionVerification.bias_measurable hb R)
    (fun k => (CanonicalMirrorClock.bias_C1 hF ho.entry_pos k).continuous.measurable)
    1 levels (fun _ => 0) eta g cost delta J hb.cost_pos (CanonicalMirrorClock.entryJump_pos hF ho)
    (calibration hBF hBmeas hBcont hnull F x hF hx hb ho haz hmiddle hgamma hbeta hentry)
    hdelta initial

include hnull R ho haz hmiddle hgamma hbeta in
/-- Convenience form: positivity is stated directly for the actual analytic
obstacle violation, with no separately chosen excess parameter. -/
theorem value_strict_of_entry_excess
    (hexcess : 0 < middle z - ActivePairBias.lowerBias F eta cost r j g a z - cost)
    (initial : Fin 3) :
    (g : EReal) < CIRSwitchingControl.value (S) levels (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial := by
  apply value_strict_all_initial_of_delta hBF hBmeas hBcont hnull F x hF hx hb R ho haz hmiddle hgamma hbeta
    (delta := middle z - ActivePairBias.lowerBias F eta cost r j g a z - cost)
    (by ring) hexcess initial

include hnull R in
/-- Standard actual-parameter interface for the mirror necessity branch. -/
theorem value_strict_all_initial
    (hgamma0 : 0 ≤ gamma) (hgz : gamma < z) (haz' : a < z)
    (hzb : z < b) (hzbeta : z < beta)
    (hmiddle' : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgammaContact : 0 < gamma →
      middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbetaContact : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost)
    (hdelta : 0 < middle z - ActivePairBias.lowerBias F eta cost r j g a z - cost)
    (initial : Fin 3) :
    (g : EReal) < CIRSwitchingControl.value (S) levels (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial :=
  value_strict_of_entry_excess hBF hBmeas hBcont hnull F x hF hx hb R
    ⟨hgamma0, hgz, hzb, hzbeta⟩ haz' hmiddle' hgammaContact hbetaContact hdelta initial

end ItoPort.CanonicalMirrorImprovement
