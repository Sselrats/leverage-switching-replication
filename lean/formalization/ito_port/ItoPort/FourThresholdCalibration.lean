import ItoPort.CompatibleStochasticCertificate
import ItoPort.SwitchingTelescoping
import ItoPort.FourThresholdPolicy

/-!
# Actual four-threshold holding and intervention calibration

The compatible bias's exact generator branches are selected by the four-
threshold continuation regions. At the four actual intervention states,
the two area equalities give the charged bias jump. Generator values at
the finite contact set use the zero-contact representative; actual CIR
singleton occupation removes these values from time integrals.

This module derives calibration from the analytic root/area equations and
actual policy geometry. A calibration or expected-gain conclusion is never
an input to the constructed-policy theorems.
-/

noncomputable section
namespace ItoPort.FourThresholdCalibration

open Switching CompatibleAreas CompatibleBias CompatibleBiasRegularity
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology BigOperators

variable {F eta cost g k gamma a u zeta b beta : ℝ}

/-- A globally measurable representative of the literal compatible generator,
with value zero at the four possible derivative contacts. -/
def rate (F eta cost g k gamma a b beta : ℝ) (i : Fin 3) : ℝ → ℝ :=
  CIRBiasIto.generator F (bias F eta cost g k gamma a b beta i)
    (CompatibleStochasticCertificate.knots gamma a b beta)

theorem rate_measurable (F eta cost g k gamma a b beta : ℝ) (i : Fin 3) :
    Measurable (rate F eta cost g k gamma a b beta i) := by
  classical
  unfold rate CIRBiasIto.generator
  apply Measurable.ite (CompatibleStochasticCertificate.knots gamma a b beta).measurableSet
    measurable_const
  exact ((measurable_const.sub measurable_id).mul (measurable_deriv _)).add
    ((measurable_id.div_const F).mul (measurable_deriv (deriv _)))

theorem rate_eq_generator (i : Fin 3) {y : ℝ}
    (hy : y ∉ CompatibleStochasticCertificate.knots gamma a b beta) :
    rate F eta cost g k gamma a b beta i y =
      GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) y :=
  CIRBiasIto.generator_eq hy

/-- The actual affine branches yield the global positive-state growth bound. -/
theorem rate_bound (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) {y : ℝ} (hy : 0 < y) :
    |rate F eta cost g k gamma a b beta i y| ≤
      CompatibleStochasticCertificate.generatorBound eta g * (1 + |y|) := by
  rw [abs_of_pos hy]
  exact CIRBiasIto.generator_abs_le (CompatibleStochasticCertificate.generatorBound_nonneg eta g)
    (fun z hz hn => CompatibleStochasticCertificate.generator_abs_le h cost i hz hn) hy

/-- Closed continuation geometry suffices off the finite derivative contacts.
The high mode exits at `zeta`, strictly below its bias contact `b`. -/
theorem generator_eq_of_holding (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) {y : ℝ} (hy : 0 < y)
    (hk : y ∉ CompatibleStochasticCertificate.knots gamma a b beta)
    (hzero : i = 0 → a ≤ y)
    (hone : i = 1 → gamma ≤ y ∧ y ≤ beta)
    (htwo : i = 2 → y ≤ zeta) :
    GeneratorIdentity.generator F (bias F eta cost g k gamma a b beta i) y +
      GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) y = g := by
  obtain ⟨hyγ, hya, _, hyβ⟩ := CompatibleStochasticCertificate.not_mem_knots hk
  fin_cases i
  · change GeneratorIdentity.generator F
      (ActivePairBias.lowerBias F eta (coupling F eta g k gamma a beta) 1 3 g a) y +
        GeneratorIdentity.reward eta 1 y = g
    rw [ActivePairBias.generator_lowerBias,
      ActivePairBias.generator_primitive_of_gt h.parameter h.a_pos h.a_root
        (lt_of_le_of_ne (hzero rfl) hya.symm)]
    ring
  · change GeneratorIdentity.generator F (fun x => middle F eta g k gamma a beta x - cost) y +
      GeneratorIdentity.reward eta 2 y = g
    rw [middle_shift_generator, generator_middle_of_between h
      (lt_of_le_of_ne (hone rfl).1 hyγ.symm) (lt_of_le_of_ne (hone rfl).2 hyβ)]
    ring
  · change GeneratorIdentity.generator F (ActivePairBias.primitive F eta 1 3 g b) y +
      GeneratorIdentity.reward eta 3 y = g
    rw [ActivePairBias.generator_primitive_of_lt h.parameter h.b_pos h.b_root hy
      ((htwo rfl).trans_lt h.zeta_lt_b)]
    ring

/-- The same holding equation for the zero-contact representative used by
actual finite-horizon Itô and calibrated-gain theorems. -/
theorem rate_eq_of_holding (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (i : Fin 3) {y : ℝ} (hy : 0 < y)
    (hk : y ∉ CompatibleStochasticCertificate.knots gamma a b beta)
    (hzero : i = 0 → a ≤ y)
    (hone : i = 1 → gamma ≤ y ∧ y ≤ beta)
    (htwo : i = 2 → y ≤ zeta) :
    rate F eta cost g k gamma a b beta i y +
      GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels i) y = g := by
  rw [rate_eq_generator i hk]
  exact generator_eq_of_holding h cost i hy hk hzero hone htwo

/-- The four permitted transition triples are calibrated by the two actual
area equations, including a possible initial switch at time zero. -/
theorem jump_eq_of_contact (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    {i j : Fin 3} {y : ℝ}
    (hcontact : (i = 0 ∧ j = 2 ∧ y = a) ∨ (i = 2 ∧ j = 1 ∧ y = zeta) ∨
      (i = 1 ∧ j = 2 ∧ y = gamma) ∨ (i = 1 ∧ j = 0 ∧ y = beta)) :
    bias F eta cost g k gamma a b beta j y - bias F eta cost g k gamma a b beta i y = cost := by
  have hc := CompatibleBiasStrip.four_threshold_calibration h hQ h23
  rcases hcontact with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2.1
  · exact hc.2.2.2


section ConstructedProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx

/-- Geometry adapter for the actual CIR state: a selector in the three
continuation regions has the holding equality for ordinary product-a.e.
time and outcome. The excluded states are removed by the proved CIR
singleton occupation theorem, not by a distributional premise. -/
theorem holding_of_geometry (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (α : ℝ≥0 → Ω → Fin 3)
    (hgeometry : ∀ t outcome,
      (α t outcome = 0 → a ≤ (S).process t outcome) ∧
      (α t outcome = 1 → gamma ≤ (S).process t outcome ∧ (S).process t outcome ≤ beta) ∧
      (α t outcome = 2 → (S).process t outcome ≤ zeta)) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      rate F eta cost g k gamma a b beta (α z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate CompatibleMeasureCertificate.levels (fun _ => 0)
          eta α (S).process z.1 z.2 = g := by
  have he := CIRSingletonOccupation.ae_avoid_countable hB hBmeas hBcont F x hF hx T
    (CompatibleStochasticCertificate.knots gamma a b beta).finite_toSet.countable
  filter_upwards [he] with z hz
  have hr : SwitchingRewardIntegrability.rewardRate CompatibleMeasureCertificate.levels
      (fun _ => 0) eta α (S).process z.1 z.2 =
      GeneratorIdentity.reward eta (CompatibleMeasureCertificate.levels (α z.1 z.2))
        ((S).process z.1 z.2) := by
    rw [SwitchingRewardIntegrability.rewardRate_eq]
    unfold GeneratorIdentity.reward
    ring
  rw [hr]
  exact rate_eq_of_holding h cost (α z.1 z.2) ((S).positive z.1 z.2) hz
    (hgeometry z.1 z.2).1 (hgeometry z.1 z.2).2.1 (hgeometry z.1 z.2).2.2

end ConstructedProcess


/-- Exact calibration for every finite jump of the actual recursive times
and labels. This deterministic statement also includes time-zero jumps. -/
theorem switchJump_eq_cost {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost)
    (hcont : ∀ outcome, Continuous fun t => X t outcome) (L₀ : Ω → Fin 3)
    {outcome : Ω} {n : ℕ} (hn : 1 ≤ n)
    (hfinite : FourThresholdPolicy.times X gamma a zeta beta L₀ n outcome < ⊤) :
    SwitchingTelescoping.switchJump (FourThresholdPolicy.times X gamma a zeta beta L₀)
      (FourThresholdPolicy.labels X gamma a zeta beta L₀) X
      (bias F eta cost g k gamma a b beta) n outcome = cost := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite.ne
  have hevent : SwitchingTelescoping.eventTime
      (FourThresholdPolicy.times X gamma a zeta beta L₀) (m + 1) outcome = t := by
    simp only [SwitchingTelescoping.eventTime, Nat.add_one_ne_zero, ite_false, ← ht]
    rfl
  have hc := FourThresholdPolicy.switch_transition gamma a zeta beta L₀
    h.gamma_lt_a (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta) hcont ht.symm
  simpa only [SwitchingTelescoping.switchJump, hevent, Nat.succ_sub_one] using
    jump_eq_of_contact h hQ h23 hc

section ActualPolicy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal
  hBmeas hBcont F x hF hx

/-- The actual recursive four-threshold policy on the constructed CIR.
Its deterministic initial mode is aligned; a boundary start may switch at zero. -/
def actualPolicy (h : RootOrder F eta g k gamma a u zeta b beta) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕 (FourThresholdPolicy.initialMode a x) :=
  FourThresholdPolicy.policy gamma a zeta beta h.gamma_lt_a
    (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta)
    (S).process (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x

local notation "P" => actualPolicy hBF hBmeas hBcont hnull F x hF hx

/-- All actual indexed jumps are calibrated on one event, including any
positive-index intervention at time zero. The transition geometry is proved
by the recursive policy construction, not assumed here. -/
theorem jump (h : RootOrder F eta g k gamma a u zeta b beta)
    (hQ : coupling F eta g k gamma a beta = cost)
    (h23 : area23 F eta k gamma zeta = 2 * cost) :
    ∀ᵐ outcome ∂μ, ∀ n : ℕ, 1 ≤ n → (P h).times n outcome < ⊤ →
      SwitchingTelescoping.switchJump (P h).times (P h).labels (S).process
        (bias F eta cost g k gamma a b beta) n outcome = cost := by
  apply ae_of_all
  intro outcome n hn ht
  exact switchJump_eq_cost h hQ h23 (S).continuous
    (fun _ => FourThresholdPolicy.initialMode a x) hn ht

/-- The full actual policy's occupied regions give its holding equality.
This concerns the full policy, not the artificial post-truncation holding
region. Contact occupation is eliminated by actual CIR estimates. -/
theorem holding (h : RootOrder F eta g k gamma a u zeta b beta)
    (cost : ℝ) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      rate F eta cost g k gamma a b beta ((P h).process z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate CompatibleMeasureCertificate.levels (fun _ => 0)
          eta (P h).process (S).process z.1 z.2 = g := by
  apply holding_of_geometry hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx h cost (P h).process
  intro t outcome
  exact (FourThresholdPolicy.policy_holding gamma a zeta beta h.gamma_lt_a
    (h.a_lt_u.trans h.u_lt_zeta) (h.zeta_lt_b.trans h.b_lt_beta) (S).process
    (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    (S).continuous x (S).initial t outcome).closed

end ActualPolicy

end ItoPort.FourThresholdCalibration
