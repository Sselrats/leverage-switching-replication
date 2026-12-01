import ItoPort.FourThresholdCalibration
import ItoPort.CompatibleAdjacentPolicy

/-!
# Calibration of the actual compatible adjacent-overlap policy

The middle continuation interval overlaps both outer holding intervals.
The recursive policy is nevertheless admissible, and its four actual boundary
transitions are calibrated by A12 = A23 = 2 cost. No disjoint-band condition,
calibration conclusion, expected-count bound, or Itô identity is assumed.
-/

noncomputable section
namespace ItoPort.CompatibleAdjacentCalibration
open Switching CompatibleAreas CompatibleBias
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {F eta cost g k gamma a u zeta b beta : ℝ}

/-- The four adjacent boundary transitions have the charged bias jump. -/
theorem jump_eq_of_contact (h : RootOrder F eta g k gamma a u zeta b beta)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    {i j : Fin 3} {y : ℝ}
    (hcontact : (i = 0 ∧ j = 1 ∧ y = u) ∨ (i = 2 ∧ j = 1 ∧ y = zeta) ∨
      (i = 1 ∧ j = 2 ∧ y = gamma) ∨ (i = 1 ∧ j = 0 ∧ y = beta)) :
    bias F eta cost g k gamma a b beta j y - bias F eta cost g k gamma a b beta i y = cost := by
  have hc := CompatibleBiasStrip.adjacent_calibration h h12 h23
  rcases hcontact with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2

/-- Every actual finite positive-index boundary jump is calibrated. -/
theorem switchJump_eq_cost {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (hcont : ∀ outcome, Continuous fun t => X t outcome) (L₀ : Ω → Fin 3)
    {outcome : Ω} {n : ℕ} (hn : 1 ≤ n)
    (hfinite : CompatibleAdjacentPolicy.times X gamma u zeta beta L₀ n outcome < ⊤) :
    SwitchingTelescoping.switchJump (CompatibleAdjacentPolicy.times X gamma u zeta beta L₀)
      (CompatibleAdjacentPolicy.labels X gamma u zeta beta L₀) X
      (bias F eta cost g k gamma a b beta) n outcome = cost := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hevent : SwitchingTelescoping.eventTime
      (CompatibleAdjacentPolicy.times X gamma u zeta beta L₀) (m + 1) outcome = t := by
    simp only [SwitchingTelescoping.eventTime, Nat.add_one_ne_zero, ite_false, ← ht]
    rfl
  have hc := CompatibleAdjacentPolicy.switch_transition gamma u zeta beta L₀
    (h.gamma_lt_a.trans h.a_lt_u) h.u_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta) hcont ht.symm
  simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one] using
    jump_eq_of_contact h h12 h23 hc

section ActualPolicy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

/-- The actual recursive adjacent-overlap policy on the constructed CIR.
Its deterministic initial mode is aligned; a boundary start may switch at zero. -/
def actualPolicy (h : RootOrder F eta g k gamma a u zeta b beta) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (CompatibleAdjacentPolicy.initialMode u x) :=
  CompatibleAdjacentPolicy.policy gamma u zeta beta (h.gamma_lt_a.trans h.a_lt_u)
    h.u_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta)
    (S).process (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x

local notation "P" => actualPolicy hBF hBmeas hBcont hnull F x hF hx

/-- All actual indexed jumps are calibrated on one event, including any
positive-index intervention at time zero. The transition geometry is proved
by the recursive policy construction, not assumed here. -/
theorem jump (h : RootOrder F eta g k gamma a u zeta b beta)
    (h12 : area12 F eta g k u beta = 2 * cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    ∀ᵐ outcome ∂μ, ∀ n : ℕ, 1 ≤ n → (P h).times n outcome < ⊤ →
      SwitchingTelescoping.switchJump (P h).times (P h).labels (S).process
        (bias F eta cost g k gamma a b beta) n outcome = cost := by
  apply ae_of_all
  intro outcome n hn ht
  exact switchJump_eq_cost h h12 h23 (S).continuous
    (fun _ => CompatibleAdjacentPolicy.initialMode u x) hn ht

/-- The full actual policy's occupied regions give its holding equality.
This concerns the full policy, not the artificial post-truncation holding
region. Contact occupation is eliminated by actual CIR estimates. -/
theorem holding (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      FourThresholdCalibration.rate F eta cost g k gamma a b beta ((P h).process z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate CompatibleMeasureCertificate.levels (fun _ => 0)
          eta (P h).process (S).process z.1 z.2 = g := by
  apply FourThresholdCalibration.holding_of_geometry hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx h cost (P h).process
  intro t outcome
  have hg := (CompatibleAdjacentPolicy.policy_holding (μ := μ) gamma u zeta beta (h.gamma_lt_a.trans h.a_lt_u)
    h.u_lt_zeta (h.zeta_lt_b.trans h.b_lt_beta) (S).process
    (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x (S).initial t outcome).closed
  exact ⟨fun hz => h.a_lt_u.le.trans (hg.1 hz), hg.2⟩

end ActualPolicy

end ItoPort.CompatibleAdjacentCalibration
