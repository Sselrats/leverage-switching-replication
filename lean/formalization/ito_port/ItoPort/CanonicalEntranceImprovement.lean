import ItoPort.CanonicalEntranceClock
import ItoPort.CanonicalPolicyCalibration
import ItoPort.CanonicalImprovementVerification

/-!
# Actual improvement through an entrance-regular middle excursion

An actual outer band, an analytic middle continuation, its upper contact,
and a strict excess at an interior entry point determine the concrete
gamma-zero policy. Its four stochastic calibration identities are proved
from actual holding and transition geometry and the explicit entrance clock.
The corrected switching Itô theorem yields finite expected counts, the
expected-average limit, and a strictly improved value from every initial mode.
No desired stochastic calibration, frequency, or gain is a premise.
-/

noncomputable section
namespace ItoPort.CanonicalEntranceImprovement
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

def excess (F eta cost r j g b z : ℝ) (middle : ℝ → ℝ) : ℝ :=
  middle z - ActivePairBias.upperBias F eta r j g b z - cost

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {eta cost r i j g a b z beta : ℝ} {middle : ℝ → ℝ}

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "U" => CanonicalDeletionVerification.bias F eta cost r j g a b middle
local notation "W" => CanonicalEntranceClock.bias F a beta
local notation "Δ" => excess F eta cost r j g b z middle
local notation "J" => CanonicalEntranceClock.entryDuration F a beta
local notation "levels" => ControlMenuMonotonicity.tripleLevels r i j

/-- The actual positive CIR drives the literal relaxed four-threshold recursion. -/
def actualPolicy (ha : 0 < a) (haz : a < z) (hzbeta : z < beta) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (FourThresholdPolicy.initialMode a x) :=
  RelaxedFourThresholdPolicy.policy 0 a z beta (ha.trans haz) haz hzbeta (S).process
    (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x

/-- Actual geometry proves each calibration field, including interventions
at time zero. The nominal lower exit at zero is excluded by positive CIR. -/
theorem calibration (hb : ActivePairHuber.Band F eta cost r j g a b)
    (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    CanonicalImprovementVerification.Calibration (u := U) (w := W)
      hBF hBmeas hBcont F x hF hx
      (actualPolicy hBF hBmeas hBcont hnull F x hF hx hb.lower_pos haz hzbeta)
      1 levels (fun _ => 0) eta g cost Δ J := by
  let p := actualPolicy hBF hBmeas hBcont hnull F x hF hx hb.lower_pos haz hzbeta
  have hhold (t : ℝ≥0) (ω : Ω) :
      FourThresholdPolicy.ContinuationOpen 0 a z beta (p.process t ω) (X t ω) :=
    RelaxedFourThresholdPolicy.policy_holding 0 a z beta (hb.lower_pos.trans haz) haz hzbeta
      (S).process (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous x (S).initial t ω
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    apply ae_of_all
    intro tω
    have hh := CanonicalPolicyCalibration.generator_eq_of_holding hb hzb
      (fun y hy _ hyb => hmiddle y hy hyb) ((S).positive tω.1 tω.2) (hhold tω.1 tω.2)
    have hr : SwitchingRewardIntegrability.rewardRate levels (fun _ => 0) eta
        p.process X tω.1 tω.2 =
        GeneratorIdentity.reward eta (levels (p.process tω.1 tω.2)) (X tω.1 tω.2) := by
      unfold SwitchingRewardIntegrability.rewardRate OccupationPremium.reward GeneratorIdentity.reward
      simp only [id_eq, sub_zero]
      ring
    change GeneratorIdentity.generator F (U (p.process tω.1 tω.2)) (X tω.1 tω.2) + _ = g
    rw [hr]
    exact hh
  · intro T
    apply ae_of_all
    intro tω
    exact CanonicalEntranceClock.holding_generator hF hb.lower_pos hzbeta
      (p.process tω.1 tω.2) ((S).positive tω.1 tω.2) (hhold tω.1 tω.2)
  · apply ae_of_all
    exact CanonicalPolicyCalibration.policy_jump_law (S).process
      (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous (S).positive x (hb.lower_pos.trans haz) haz hzbeta U
      (fun l => cost + if l = 1 then Δ else 0) (fun _ _ _ hy ht =>
        CanonicalPolicyCalibration.jump_eq_of_transition hb
          (fun h => (lt_irrefl (0 : ℝ) h).elim) hbeta
          (by unfold excess; ring) hy ht)
  · apply ae_of_all
    exact CanonicalPolicyCalibration.policy_jump_law (S).process
      (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
      (S).continuous (S).positive x (hb.lower_pos.trans haz) haz hzbeta W
      (fun l => if l = 1 then J else 0) (fun _ _ _ hy ht =>
        CanonicalEntranceClock.transition_jump_to_one hF hb.lower_pos
          (haz.trans hzbeta) hy ht)

/-- The actual entrance excursion has the exact improved expected-average
and liminf gain, with finite expected counts on every finite horizon. -/
theorem policy_gain (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost) :
    let p := actualPolicy hBF hBmeas hBcont hnull F x hF hx hb.lower_pos haz hzbeta
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) levels (fun _ => 0) eta cost hb.cost_pos.le
          p t.toNNReal / (t : EReal)) atTop (𝓝 ((g + Δ / J : ℝ) : EReal)) ∧
      CIRSwitchingControl.gain (S) levels (fun _ => 0) eta cost hb.cost_pos.le p =
        ((g + Δ / J : ℝ) : EReal) := by
  intro p
  obtain ⟨Ru⟩ := CanonicalDeletionVerification.bias_regularity hb R
  obtain ⟨Rw⟩ := CanonicalEntranceClock.bias_regularity hF hb.lower_pos
    (hb.lower_pos.trans (haz.trans hzbeta)).le
  exact CanonicalImprovementVerification.gain_eq_of_clock hBF hBmeas hBcont hnull
    F x hF hx p Ru Rw (CanonicalDeletionVerification.bias_measurable hb R)
    (fun k => (CanonicalEntranceClock.bias_C1 hF hb.lower_pos beta k).continuous.measurable)
    1 levels (fun _ => 0) eta g cost Δ J hb.cost_pos
    (CanonicalEntranceClock.entryDuration_pos hF hb.lower_pos (haz.trans hzbeta))
    (calibration hBF hBmeas hBcont hnull F x hF hx hb haz hzb hzbeta hmiddle hbeta)

def initializedPolicy (ha : 0 < a) (haz : a < z) (hzbeta : z < beta) (initial : Fin 3) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 initial :=
  PolicyInitializationGain.transfer
    (actualPolicy hBF hBmeas hBcont hnull F x hF hx ha haz hzbeta) initial

theorem initialized_policy_gain (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost)
    (initial : Fin 3) :
    let p := initializedPolicy hBF hBmeas hBcont hnull F x hF hx hb.lower_pos haz hzbeta initial
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain (S) levels (fun _ => 0) eta cost hb.cost_pos.le
          p t.toNNReal / (t : EReal)) atTop (𝓝 ((g + Δ / J : ℝ) : EReal)) ∧
      CIRSwitchingControl.gain (S) levels (fun _ => 0) eta cost hb.cost_pos.le p =
        ((g + Δ / J : ℝ) : EReal) := by
  let p := actualPolicy hBF hBmeas hBcont hnull F x hF hx hb.lower_pos haz hzbeta
  obtain ⟨hcount, hlim, hgain⟩ := policy_gain hBF hBmeas hBcont hnull F x hF hx
    hb R haz hzb hzbeta hmiddle hbeta
  refine ⟨fun T => (PolicyInitializationGain.transfer_count_integrable_iff p initial T).2 (hcount T),
    ?_, ?_⟩
  · exact PolicyInitializationGain.average_transfer_tendsto (S) levels (fun _ => 0)
      eta cost hb.cost_pos.le p initial hlim
  · exact (PolicyInitializationGain.gain_transfer (S) levels (fun _ => 0)
      eta cost hb.cost_pos.le p initial).trans hgain

include hnull in
/-- A literal positive analytic excess yields strict improvement of the
actual full-menu value from every prescribed initial mode. -/
theorem value_strict_all_initial (hb : ActivePairHuber.Band F eta cost r j g a b)
    (R : CanonicalDeletionVerification.MiddleRegularity F middle)
    (haz : a < z) (hzb : z < b) (hzbeta : z < beta)
    (hmiddle : ∀ y, 0 < y → y < beta →
      GeneratorIdentity.generator F middle y + GeneratorIdentity.reward eta i y = g)
    (hbeta : middle beta = ActivePairBias.lowerBias F eta cost r j g a beta - cost)
    (hdelta : 0 < Δ) (initial : Fin 3) :
    (g : EReal) < CIRSwitchingControl.value (S) levels (fun _ => 0)
      eta cost hb.cost_pos.le 𝓕 initial := by
  have hg := (initialized_policy_gain hBF hBmeas hBcont hnull F x hF hx
    hb R haz hzb hzbeta hmiddle hbeta initial).2.2
  have hle := CIRSwitchingControl.gain_le_value (S) levels (fun _ => 0)
    eta cost hb.cost_pos.le
      (initializedPolicy hBF hBmeas hBcont hnull F x hF hx hb.lower_pos haz hzbeta initial)
  rw [hg] at hle
  have hJ := CanonicalEntranceClock.entryDuration_pos hF hb.lower_pos (haz.trans hzbeta)
  have hlt : (g : EReal) < ((g + Δ / J : ℝ) : EReal) := by
    exact_mod_cast (lt_add_of_pos_right g (div_pos hdelta hJ))
  exact hlt.trans_le hle

end ItoPort.CanonicalEntranceImprovement
