import ItoPort.CanonicalEntryClock
import ItoPort.CanonicalPolicyCalibration
import ItoPort.CanonicalImprovementVerification

/-!
# Actual improvement through a positive lower middle contact

An actual outer band, a regular analytic middle continuation with its two
contact values, and a strict excess at an interior entry determine the concrete
nonreflected policy. The lower middle contact may lie on either side of the
outer entry `a`; only `gamma < z`, `a < z < b`, and `z < beta` are used.

The actual policy's holding and jump geometry derives all four calibration
identities. The explicit clock then yields finite expected counts, the exact
expected-average gain, and strict value improvement from every initial mode.
The middle continuation equation and contact values remain explicit analytic
inputs, for subsequent discharge by the canonical majorant construction.
No desired gain, expected count, or stochastic identity is an input.
-/

noncomputable section
namespace ItoPort.CanonicalFiniteImprovement
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- Literal excess of the middle continuation over the outer high-mode bias. -/
def excess (F eta cost r j g b z : ℝ) (middle : ℝ → ℝ) : ℝ :=
  middle z - ActivePairBias.upperBias F eta r j g b z - cost

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost r i j g gamma a b z beta : ℝ} {middle : ℝ → ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "U" => CanonicalDeletionVerification.bias F eta cost r j g a b middle
local notation "W" => CanonicalEntryClock.bias F gamma a z beta
local notation "Δ" => excess F eta cost r j g b z middle
local notation "J" => CanonicalEntryClock.entryJump F gamma a z beta
local notation "levels" => ControlMenuMonotonicity.tripleLevels r i j

/-- The actual original-state relaxed four-threshold recursion. -/
def actualPolicy (hgz : gamma < z) (haz : a < z) (hzbeta : z < beta) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (FourThresholdPolicy.initialMode a x) :=
  RelaxedFourThresholdPolicy.policy gamma a z beta hgz haz hzbeta (S).process
    (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x

/-- Pointwise analytic identities and the actual recursion imply all common-
event jump and product-almost-everywhere holding calibration fields. -/
theorem calibration (hb : ActivePairHuber.Band F eta cost r j g a b)
    (hg : 0 < gamma) (hgz : gamma < z) (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    CanonicalImprovementVerification.Calibration (u := U) (w := W)
      hBF hBmeas hBcont F x hF hx
      (actualPolicy hBF hBmeas hBcont hnull F x hF hx hgz haz hzbeta)
      1 levels (fun _ => 0) eta g cost Δ J := by
  let p := actualPolicy hBF hBmeas hBcont hnull F x hF hx hgz haz hzbeta
  have hhold (t : ℝ≥0) (outcome : Ω) :
      FourThresholdPolicy.ContinuationOpen gamma a z beta (p.process t outcome) (X t outcome) :=
    RelaxedFourThresholdPolicy.policy_holding gamma a z beta hgz haz hzbeta
      (S).process (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous x (S).initial t outcome
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    apply ae_of_all
    intro tw
    have hh := CanonicalPolicyCalibration.generator_eq_of_holding hb hzb hmiddle
      ((S).positive tw.1 tw.2) (hhold tw.1 tw.2)
    have hr : SwitchingRewardIntegrability.rewardRate levels (fun _ => 0) eta
        p.process X tw.1 tw.2 =
        GeneratorIdentity.reward eta (levels (p.process tw.1 tw.2)) (X tw.1 tw.2) := by
      unfold SwitchingRewardIntegrability.rewardRate OccupationPremium.reward GeneratorIdentity.reward
      simp only [id_eq, sub_zero]
      ring
    change GeneratorIdentity.generator F (U (p.process tw.1 tw.2)) (X tw.1 tw.2) + _ = g
    rw [hr]
    exact hh
  · intro T
    apply ae_of_all
    intro tw
    exact CanonicalEntryClock.generator_eq_of_holding hF hg hb.lower_pos
      (p.process tw.1 tw.2) ((S).positive tw.1 tw.2) (hhold tw.1 tw.2)
  · apply ae_of_all
    exact CanonicalPolicyCalibration.policy_jump_law (S).process
      (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous (S).positive x hgz haz hzbeta U
      (fun l => cost + if l = 1 then Δ else 0) (fun _ _ _ hy ht =>
        CanonicalPolicyCalibration.jump_eq_of_transition hb (fun _ => hgamma) hbeta
          (by unfold excess; ring) hy ht)
  · apply ae_of_all
    exact CanonicalPolicyCalibration.policy_jump_law (S).process
      (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous (S).positive x hgz haz hzbeta W
      (fun l => if l = 1 then J else 0) (fun _ _ _ _ ht =>
        CanonicalEntryClock.jump_eq_of_transition hF hg hb.lower_pos hgz haz hzbeta ht)

/-- Exact actual gain and genuine finite expected counts for the constructed
policy. The gain formula itself does not require the excess to be positive. -/
theorem policy_gain (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 < gamma) (hgz : gamma < z) (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    let p := actualPolicy hBF hBmeas hBcont hnull F x hF hx hgz haz hzbeta
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count p.times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) levels (fun _ => 0) eta cost hb.cost_pos.le
          p t.toNNReal / (t : EReal)) atTop (𝓝 ((g + Δ / J : ℝ) : EReal)) ∧
      CIRSwitchingControl.gain (S) levels (fun _ => 0) eta cost hb.cost_pos.le p =
        ((g + Δ / J : ℝ) : EReal) := by
  intro p
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  obtain ⟨Rw⟩ := CanonicalEntryClock.bias_regularity hF hg hb.lower_pos
    (hg.trans hgz).le ((hg.trans hgz).trans hzbeta).le
  exact CanonicalImprovementVerification.gain_eq_of_clock hBF hBmeas hBcont hnull
    F x hF hx p Ru Rw (CanonicalDeletionVerification.bias_measurable hb R)
    (fun k => (CanonicalEntryClock.bias_C1 hF hg hb.lower_pos k).continuous.measurable)
    1 levels (fun _ => 0) eta g cost Δ J hb.cost_pos
    (CanonicalEntryClock.entryJump_pos hF hg hb.lower_pos hgz haz hzbeta)
    (calibration hBF hBmeas hBcont hnull F x hF hx hb hg hgz haz hzb hzbeta hmiddle hgamma hbeta)

include hnull in
/-- A strict literal analytic excess implies strict improvement of the actual
three-mode control value for every prescribed initial mode. -/
theorem value_strict_all_initial (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (hg : 0 < gamma) (hgz : gamma < z) (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → gamma < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hgamma : middle gamma = ActivePairBias.upperBias F eta r j g b gamma - cost)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost)
    (hdelta : 0 < Δ) (initial : Fin 3) :
    (g : EReal) < CIRSwitchingControl.value (S) levels (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial := by
  let p := actualPolicy hBF hBmeas hBcont hnull F x hF hx hgz haz hzbeta
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  obtain ⟨Rw⟩ := CanonicalEntryClock.bias_regularity hF hg hb.lower_pos
    (hg.trans hgz).le ((hg.trans hgz).trans hzbeta).le
  exact CanonicalImprovementVerification.value_strict_all_initial hBF hBmeas hBcont hnull
    F x hF hx p Ru Rw (CanonicalDeletionVerification.bias_measurable hb R)
    (fun k => (CanonicalEntryClock.bias_C1 hF hg hb.lower_pos k).continuous.measurable)
    1 levels (fun _ => 0) eta g cost Δ J hb.cost_pos
    (CanonicalEntryClock.entryJump_pos hF hg hb.lower_pos hgz haz hzbeta)
    (calibration hBF hBmeas hBcont hnull F x hF hx hb hg hgz haz hzb hzbeta hmiddle hgamma hbeta)
    hdelta initial

end ItoPort.CanonicalFiniteImprovement
