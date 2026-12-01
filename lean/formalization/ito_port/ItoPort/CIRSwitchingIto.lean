import ItoPort.CIRBiasIto
import ItoPort.FiniteSwitchingIto
import ItoPort.StochasticVerificationLimit

/-!
# Actual finite-index switching Itô identities for constructed CIR

Finite positive-state bias regularity supplies actual modewise Itô formulas
and continuous martingales in the supplied Brownian filtration. Those formulas
are placed on one common event before evaluation at the policy's random times.
The actual finite-index holding partition then proves integrability of the jump
sum and its expected identity for every admissible indexed policy. No expected
count, centering, or finite-policy stochastic formula is assumed.
-/

noncomputable section
namespace ItoPort.CIRSwitchingIto

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- Analytic hypotheses on a finite family of positive-state biases. Contact
sets may vary between modes. The stochastic conclusions are not fields. -/
structure Regularity {n : ℕ} (F : ℝ) (u : Fin (n + 1) → ℝ → ℝ) where
  knots : Fin (n + 1) → Finset ℝ
  first : ∀ i, ContDiffOn ℝ 1 (u i) (Ioi 0)
  second : ∀ i, ContDiffOn ℝ 2 (u i) (Ioi 0 \ (knots i : Set ℝ))
  slopeConstant : ℝ
  slope_nonneg : 0 ≤ slopeConstant
  slope_bound : ∀ i y, 0 < y → |deriv (u i) y| ≤ slopeConstant
  generatorConstant : ℝ
  generator_nonneg : 0 ≤ generatorConstant
  generator_bound : ∀ i y, 0 < y → y ∉ knots i →
    |Switching.GeneratorIdentity.generator F (u i) y| ≤ generatorConstant * (1 + y)

variable {n : ℕ} {F : ℝ} {u : Fin (n + 1) → ℝ → ℝ}

/-- A globally measurable generator representative: zero off the positive
state space and at the mode's finite contacts, literal generator elsewhere. -/
def rate (R : Regularity F u) (i : Fin (n + 1)) (y : ℝ) : ℝ :=
  if 0 < y then CIRBiasIto.generator F (u i) (R.knots i) y else 0

theorem rate_of_pos (R : Regularity F u) (i : Fin (n + 1)) {y : ℝ} (hy : 0 < y) :
    rate R i y = CIRBiasIto.generator F (u i) (R.knots i) y := by
  simp only [rate, ite_eq_left hy]

theorem rate_eq_generator (R : Regularity F u) (i : Fin (n + 1))
    {y : ℝ} (hy : 0 < y) (hd : y ∉ R.knots i) :
    rate R i y = Switching.GeneratorIdentity.generator F (u i) y := by
  rw [rate_of_pos R i hy, CIRBiasIto.generator_eq hd]

theorem rate_measurable (R : Regularity F u) (i : Fin (n + 1)) : Measurable (rate R i) := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
  · have hm := CIRBiasIto.generator_comp_measurable (F := F) (R.first i) (R.knots i) (R.second i)
      (Y := fun y : Ioi (0 : ℝ) => (y : ℝ)) measurable_subtype_coe (fun y => y.property)
    convert hm using 1
    funext y
    exact rate_of_pos R i y.property
  · have he : (Ioi (0 : ℝ))ᶜ.domRestrict (rate R i) = fun _ => (0 : ℝ) := by
      funext y
      exact ite_eq_right y.property
    rw [he]
    exact measurable_const

theorem rate_abs_le (R : Regularity F u) (i : Fin (n + 1)) (y : ℝ) :
    |rate R i y| ≤ R.generatorConstant * (1 + |y|) := by
  by_cases hy : 0 < y
  · rw [rate_of_pos R i hy, abs_of_pos hy]
    exact CIRBiasIto.generator_abs_le R.generator_nonneg (R.generator_bound i) hy
  · rw [rate, ite_eq_right hy, abs_zero]
    exact mul_nonneg R.generator_nonneg (by positivity)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x) (R : Regularity F u)

local notation "A" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

/-- Every representative mode rate has genuine product L¹ on every horizon. -/
theorem rate_integrable_prod (T : ℝ≥0) (i : Fin (n + 1)) :
    Integrable (fun z : ℝ≥0 × Ω => rate R i (X z.1 z.2)) ((timeMeasure_T T).prod μ) := by
  apply (CIRBiasIto.generator_integrable_prod hBF.toIsPreBrownianReal hBmeas hBcont
    F x hF hx (R.first i) (R.knots i) (R.second i)
    R.generator_nonneg (R.generator_bound i) T).congr
  exact ae_of_all _ (fun z => (rate_of_pos R i ((A).positive z.1 z.2)).symm)

/-- The representative mode rates equal the literal CIR generators
simultaneously for every mode, for product-almost every time and outcome. -/
theorem rate_ae_eq (T : ℝ≥0) :
    ∀ i : Fin (n + 1), (fun z : ℝ≥0 × Ω => rate R i (X z.1 z.2))
      =ᵐ[(timeMeasure_T T).prod μ]
        fun z => Switching.GeneratorIdentity.generator F (u i) (X z.1 z.2) := by
  intro i
  filter_upwards [CIRBiasIto.generator_ae_eq hBF.toIsPreBrownianReal hBmeas hBcont
    F x hF hx (f := u i) (R.knots i) T] with z hz
  exact (rate_of_pos R i ((A).positive z.1 z.2)).trans hz

include hnull in
/-- Actual modewise continuous martingales and formulas share one event.
All random-time evaluations in the switching theorem use this common event. -/
theorem exists_modewise_formula (T : ℝ≥0) :
    ∃ M : Fin (n + 1) → ℝ≥0 → Ω → ℝ,
      (∀ i ω, Continuous fun t => M i t ω) ∧
      (∀ i, Martingale (M i) 𝓕 μ) ∧
      (∀ i t ω, M i t ω = M i (min t T) ω) ∧
      (∀ᵐ ω ∂μ, ∀ i t, t ≤ T → u i (X t ω) = u i (X 0 ω) +
        (∫ s, rate R i (X s ω) ∂timeMeasure_T t) + M i t ω) := by
  choose M hMc hMm hMmod hMfreeze hMeq using (fun i : Fin (n + 1) =>
    CIRBiasIto.exists_filtered_formula hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
      (R.first i) R.slope_nonneg (R.slope_bound i) (R.knots i) (R.second i)
      R.generator_nonneg (R.generator_bound i) T hBF hnull)
  refine ⟨M, hMc, hMm, hMfreeze, ?_⟩
  filter_upwards [ae_all_iff.mpr hMeq] with ω hω i t ht
  have hd : (∫ s, rate R i (X s ω) ∂timeMeasure_T t) =
      ∫ s, CIRBiasIto.generator F (u i) (R.knots i) (X s ω) ∂timeMeasure_T t := by
    apply integral_congr_ae
    exact ae_of_all _ (fun s => rate_of_pos R i ((A).positive s ω))
  rw [CIRUnclippedPath.process_zero, hd]
  exact hω i t ht

variable {initialLabel : Fin (n + 1)}
  (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel)

/-- The actual policy's initial selected bias is the fixed initial bias. -/
theorem initial_integral :
    (∫ ω, u (p.labels 0 ω) (X 0 ω) ∂μ) = u initialLabel x := by
  simp [p.initial_label, CIRUnclippedPath.process_zero]

include hnull in
/-- Any actual admissible indexed policy has a genuine finite-index jump
sum and the expected Itô identity. No finite expected-count premise is used. -/
theorem finite_identity_at (T : ℝ≥0) (m : ℕ) :
    Integrable (SwitchingTelescoping.truncatedJumpSum p.times p.labels X u m T) μ ∧
      (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω) (X T ω) ∂μ) -
        (∫ ω, u (p.labels 0 ω) (X 0 ω) ∂μ) =
      (∫ ω, CalibratedSwitchingLimit.timeIntegral (rate R)
        (SwitchingLabel.truncatedProcess p.times p.labels m) X T ω ∂μ) +
      ∫ ω, SwitchingTelescoping.truncatedJumpSum p.times p.labels X u m T ω ∂μ := by
  obtain ⟨M, hMc, hMm, _, hformula⟩ :=
    exists_modewise_formula hBF hBmeas hBcont hnull F x hF hx R T
  have hinit (i : Fin (n + 1)) : Integrable (fun ω => u i (X 0 ω)) μ := by
    simpa only [CIRUnclippedPath.process_zero] using (integrable_const (u i x) :
      Integrable (fun _ : Ω => u i x) μ)
  exact FiniteSwitchingIto.expected_identity p.times p.labels p.stopping p.initial_measurable
    p.label_measurable (p.ordered.and p.no_accumulation) X u (rate R)
    M hMm hMc T hinit (rate_integrable_prod hBF hBmeas hBcont F x hF hx R T) hformula m

include hnull in
/-- The actual finite-index expected identity with the deterministic initial
bias written explicitly, suitable for calibrated-policy gain limits. -/
theorem expected_identity (T : ℝ≥0) (m : ℕ) :
    Integrable (SwitchingTelescoping.truncatedJumpSum p.times p.labels X u m T) μ ∧
      (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω) (X T ω) ∂μ) -
        u initialLabel x =
      (∫ ω, CalibratedSwitchingLimit.timeIntegral (rate R)
        (SwitchingLabel.truncatedProcess p.times p.labels m) X T ω ∂μ) +
      ∫ ω, SwitchingTelescoping.truncatedJumpSum p.times p.labels X u m T ω ∂μ := by
  simpa only [initial_integral hBF hBmeas hBcont F x hF hx p] using
    finite_identity_at hBF hBmeas hBcont hnull F x hF hx R p T m

include hnull in
/-- Discharge the verification-limit interface from actual CIR and bias
regularity for every policy in the manuscript's full admissible class. -/
theorem finiteIdentity :
    StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels X u (rate R) where
  rate_integrable T m := FiniteSwitchingIto.truncated_rate_integrable
    p.times p.labels p.stopping p.initial_measurable p.label_measurable
    (p.ordered.and p.no_accumulation) X (rate R) T
    (rate_integrable_prod hBF hBmeas hBcont F x hF hx R T) m
  jump_integrable T m := (finite_identity_at hBF hBmeas hBcont hnull F x hF hx R p T m).1
  identity T m := (finite_identity_at hBF hBmeas hBcont hnull F x hF hx R p T m).2

include hnull in
/-- A product-a.e. coefficient equality permits any desired generator version.
This premise only identifies functions, and does not assume an Itô formula. -/
theorem finiteIdentity_of_ae_eq (L : Fin (n + 1) → ℝ → ℝ)
    (hL : ∀ T i, (fun z : ℝ≥0 × Ω => rate R i (X z.1 z.2))
      =ᵐ[(timeMeasure_T T).prod μ] fun z => L i (X z.1 z.2)) :
    StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels X u L := by
  have hf := finiteIdentity hBF hBmeas hBcont hnull F x hF hx R p
  have hselected (T : ℝ≥0) (m : ℕ) :
      (fun z : ℝ≥0 × Ω => rate R (SwitchingLabel.truncatedProcess p.times p.labels m z.1 z.2)
        (X z.1 z.2)) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => L (SwitchingLabel.truncatedProcess p.times p.labels m z.1 z.2) (X z.1 z.2) := by
    filter_upwards [ae_all_iff.mpr (hL T)] with z hz
    exact hz _
  refine ⟨fun T m => (hf.rate_integrable T m).congr (hselected T m),
    hf.jump_integrable, ?_⟩
  intro T m
  have hright := (hf.rate_integrable T m).congr (hselected T m)
  have he : (∫ ω, CalibratedSwitchingLimit.timeIntegral (rate R)
      (SwitchingLabel.truncatedProcess p.times p.labels m) X T ω ∂μ) =
      ∫ ω, CalibratedSwitchingLimit.timeIntegral L
        (SwitchingLabel.truncatedProcess p.times p.labels m) X T ω ∂μ := by
    exact (integral_prod_symm _ (hf.rate_integrable T m)).symm.trans
      ((integral_congr_ae (hselected T m)).trans (integral_prod_symm _ hright))
  rw [← he]
  exact hf.identity T m

include hnull R in
/-- In particular, the finite-index identity uses the literal manuscript
CIR generator, with its integrability proved rather than presumed. -/
theorem actualFiniteIdentity :
    StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels X u
      (fun i => Switching.GeneratorIdentity.generator F (u i)) :=
  finiteIdentity_of_ae_eq hBF hBmeas hBcont hnull F x hF hx R p
    (fun i => Switching.GeneratorIdentity.generator F (u i))
    (rate_ae_eq hBF hBmeas hBcont F x hF hx R)

end ItoPort.CIRSwitchingIto
