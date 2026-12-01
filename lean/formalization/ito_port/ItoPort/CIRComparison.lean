import ItoPort.CIRPositiveUniqueness
import ItoPort.CompactItoFormula
import ItoPort.SingletonOccupation
import ItoPort.ContinuousItoAlgebra

/-!
# Same-driver positive CIR comparison

The local construction uses the minimal actual raw-L2 solution interface.
Compact stopping supplies coefficient bounds without a random-time moment
assumption. A genuine smooth positive-part barrier and the proved compact
Ito formula force zero positive-part expectation; no occupation estimate at
the meeting point or comparison premise is required. Positive continuous
paths then remove localization on one event for all times.

For the existing constructed-solution interface, the genuine CIR mean fields
give the exact expected distance `exp(-t) * |x₀-y₀|`. The minimal comparison
theorem itself uses no moment field. This remains the existing augmented
Brownian raw-L2 solution class, not a new locally-L2 semimartingale framework.

The common-exit setup and exhaustion argument adapt the internal audited
`CIRPositiveUniqueness` and `CIRLyapunovFormula` modules.
-/

noncomputable section
namespace ItoPort.CIRComparison

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open MathFin.ItoIntegralProcessGeneral
open CIRLocalCoefficients ClippedCoefficientComparison
open AugmentedStoppedIntegrand
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F x₀ y₀ : ℝ}

variable (a b : ℝ)
  (S : CIRPositiveUniqueness.Solution (μ := μ) hBmeas F x₀)
  (R : CIRPositiveUniqueness.Solution (μ := μ) hBmeas F y₀)

local notation "ρ" => commonExit a b S.process R.process

def difference (t : ℝ≥0) (outcome : Ω) : ℝ :=
  stoppedProcess S.process ρ t outcome - stoppedProcess R.process ρ t outcome

def driftDifference (t : ℝ≥0) (outcome : Ω) : ℝ :=
  CIRPredictable.stoppingMask ρ t outcome *
    (drift (S.process t outcome) - drift (R.process t outcome))

def diffusionDifference (t : ℝ≥0) (outcome : Ω) : ℝ :=
  CIRPredictable.stoppingMask ρ t outcome *
    (diffusion F (S.process t outcome) - diffusion F (R.process t outcome))

theorem commonExit_stopping : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ :=
  commonExit_isStoppingTime a b S.adapted R.adapted S.continuous R.continuous

theorem difference_continuous (outcome : Ω) :
    Continuous fun t => difference a b S R t outcome :=
  (ClippedStoppedEnergy.stoppedProcess_continuous S.continuous ρ outcome).sub
    (ClippedStoppedEnergy.stoppedProcess_continuous R.continuous ρ outcome)

theorem difference_adapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (difference a b S R) :=
  (S.adapted.stoppedProcess S.continuous (commonExit_stopping a b S R)).sub
    (R.adapted.stoppedProcess R.continuous (commonExit_stopping a b S R))

theorem difference_zero (outcome : Ω) : difference a b S R 0 outcome = x₀ - y₀ := by
  simp only [difference, stoppedProcess_eq_before (show
    ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ ρ outcome from bot_le), S.initial, R.initial]

theorem difference_range (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (t : ℝ≥0) (outcome : Ω) : difference a b S R t outcome ∈ Icc (a - b) (b - a) := by
  have h := stopped_commonExit_mem_Icc (a := a) (b := b) (ω := outcome) S.continuous R.continuous
    (by simpa only [S.initial outcome] using hx) (by simpa only [R.initial outcome] using hy) t
  change a - b ≤ _ ∧ _ ≤ b - a
  dsimp [difference]
  constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

theorem difference_abs_le (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (t : ℝ≥0) (outcome : Ω) : |difference a b S R t outcome| ≤ b - a := by
  have h := difference_range a b S R hx hy t outcome
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

theorem driftDifference_adapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (driftDifference a b S R) := by
  intro t
  exact (CIRPredictable.stoppingMask_stronglyAdapted (commonExit_stopping a b S R) t).mul
    ((drift_lipschitz.continuous.comp_stronglyMeasurable (S.adapted t)).sub
      (drift_lipschitz.continuous.comp_stronglyMeasurable (R.adapted t)))

theorem diffusionDifference_adapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (diffusionDifference a b S R) := by
  have hc : Continuous (diffusion F) := by unfold diffusion; fun_prop
  intro t
  exact (CIRPredictable.stoppingMask_stronglyAdapted (commonExit_stopping a b S R) t).mul
    ((hc.comp_stronglyMeasurable (S.adapted t)).sub (hc.comp_stronglyMeasurable (R.adapted t)))

theorem driftDifference_leftContinuous (outcome : Ω) :
    IsLeftContinuous fun t => driftDifference a b S R t outcome := by
  intro t
  exact (CIRPredictable.stoppingMask_leftContinuous ρ outcome t).mul
    (((drift_lipschitz.continuous.comp (S.continuous outcome)).sub
      (drift_lipschitz.continuous.comp (R.continuous outcome))).continuousWithinAt)

theorem diffusionDifference_leftContinuous (outcome : Ω) :
    IsLeftContinuous fun t => diffusionDifference a b S R t outcome := by
  have hc : Continuous (diffusion F) := by unfold diffusion; fun_prop
  intro t
  exact (CIRPredictable.stoppingMask_leftContinuous ρ outcome t).mul
    (((hc.comp (S.continuous outcome)).sub (hc.comp (R.continuous outcome))).continuousWithinAt)

theorem driftDifference_eq (t : ℝ≥0) (outcome : Ω) :
    driftDifference a b S R t outcome =
      -CIRPredictable.stoppingMask ρ t outcome * difference a b S R t outcome := by
  by_cases ht : (t : WithTop ℝ≥0) ≤ ρ outcome
  · simp only [driftDifference, difference, CIRPredictable.stoppingMask, ht, ite_true,
      stoppedProcess_eq_before ht, one_mul, drift]
    ring
  · simp only [driftDifference, CIRPredictable.stoppingMask, ht, ite_false, zero_mul, neg_zero]

theorem driftDifference_bound (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (t : ℝ≥0) (outcome : Ω) : |driftDifference a b S R t outcome| ≤ b - a := by
  rw [driftDifference_eq]
  have hm : |CIRPredictable.stoppingMask ρ t outcome| ≤ 1 := by
    unfold CIRPredictable.stoppingMask
    split_ifs <;> norm_num
  rw [abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
    (by simpa using difference_abs_le a b S R hx hy t outcome)

theorem diffusionDifference_lipschitz (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hF : 0 < F) (ha : 0 < a) (t : ℝ≥0) (outcome : Ω) :
    |diffusionDifference a b S R t outcome| ≤
      (diffusionConstant F a : ℝ) * |difference a b S R t outcome| := by
  by_cases ht : (t : WithTop ℝ≥0) ≤ ρ outcome
  · have hr := state_mem_Icc_until_commonExit S.continuous R.continuous
      (by simpa only [S.initial outcome] using hx) (by simpa only [R.initial outcome] using hy) ht
    simp only [diffusionDifference, CIRPredictable.stoppingMask, ht, ite_true, one_mul,
      difference, stoppedProcess_eq_before ht]
    simpa only [Real.dist_eq] using (diffusion_lipschitzOn hF ha).dist_le_mul _ hr.1 _ hr.2
  · simp only [diffusionDifference, CIRPredictable.stoppingMask, ht, ite_false, zero_mul, abs_zero]
    positivity

theorem diffusionDifference_bound (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hF : 0 < F) (ha : 0 < a) (t : ℝ≥0) (outcome : Ω) :
    |diffusionDifference a b S R t outcome| ≤ (diffusionConstant F a : ℝ) * (b - a) :=
  (diffusionDifference_lipschitz a b S R hx hy hF ha t outcome).trans
    (mul_le_mul_of_nonneg_left (difference_abs_le a b S R hx hy t outcome) (NNReal.coe_nonneg _))

/-- The actual raw class of the bounded stopped diffusion difference. -/
def coefficientClass (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hF : 0 < F) (ha : 0 < a) (T : ℝ≥0) : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  ItoPartitionApproximation.coefficientClass T hBmeas (diffusionDifference a b S R)
    (diffusionDifference_adapted a b S R) (diffusionDifference_leftContinuous a b S R)
    (fun t _ outcome => diffusionDifference_bound a b S R hx hy hF ha t outcome)

theorem coefficientClass_eq_stopped_sub (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hF : 0 < F) (ha : 0 < a) (T : ℝ≥0) :
    coefficientClass a b S R hx hy hF ha T =
      augStopLp T hBmeas (StoppingApproximation.cap T ρ)
        (StoppingApproximation.cap_isStoppingTime _ T (commonExit_stopping a b S R))
        (S.diffusionClass T - R.diffusionClass T) := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  have hc := ItoPartitionApproximation.coefficientClass_ae_eq T hBmeas
    (diffusionDifference a b S R) (diffusionDifference_adapted a b S R)
    (diffusionDifference_leftContinuous a b S R)
    (fun t _ outcome => diffusionDifference_bound a b S R hx hy hF ha t outcome)
  have hm := coeFn_augStopLp T hBmeas (StoppingApproximation.cap T ρ)
    (StoppingApproximation.cap_isStoppingTime _ T (commonExit_stopping a b S R))
    (S.diffusionClass T - R.diffusionClass T)
  have htime : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ≤ T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono fun _ h => h.2
  filter_upwards [hc, hm, S.diffusionClass_coe T, R.diffusionClass_coe T, htime,
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (Lp.coeFn_sub (S.diffusionClass T) (R.diffusionClass T))] with z hc hm hS hR ht hsub
  change (ItoPartitionApproximation.coefficientClass T hBmeas _ _ _ _) z = _
  rw [hc, hm, hsub, Pi.sub_apply, hS, hR]
  have he : z.1 ≤ StoppingApproximation.cap T ρ z.2 ↔ (z.1 : WithTop ℝ≥0) ≤ ρ z.2 := by
    rw [← WithTop.coe_le_coe, StoppingApproximation.coe_cap, le_min_iff]
    exact and_iff_left (WithTop.coe_le_coe.mpr ht)
  simp only [Function.uncurry_def, diffusionDifference, StoppedIntegrandLimit.mask_eq_if,
    CIRPredictable.stoppingMask, he]

/-- Actual subtraction and stopping of both solution equations, with their
possibly different deterministic initial states retained. -/
theorem difference_equation (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (ha : 0 < a) (T : ℝ≥0) :
    ∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, t ≤ T → difference a b S R t outcome = x₀ - y₀ +
      DriftQuadraticVariation.drift (fun s => driftDifference a b S R s outcome) t +
      itoContinuousMod T hBmeas (coefficientClass a b S R hx hy hF ha T) t outcome := by
  let φ := S.diffusionClass T - R.diffusionClass T
  have hn := AugmentedStoppedProcess.continuousMod_augStopLp_cap hB T hBmeas hBcont
    (commonExit_stopping a b S R) φ
  have hs := ContinuousItoAlgebra.add_on_horizon hB T hBmeas hBcont φ (R.diffusionClass T)
  have hφ : φ + R.diffusionClass T = S.diffusionClass T := sub_add_cancel _ _
  rw [hφ] at hs
  filter_upwards [S.equation T, R.equation T, hn, hs] with outcome hS hR hn hs t ht
  have hcap := (StoppingApproximation.cap_le t ρ outcome).trans ht
  have hiS := S.drift_integrable t outcome
  have hiR := R.drift_integrable t outcome
  have hdS := StoppedDrift.integral_cap_eq_mask t ρ hiS outcome
  have hdR := StoppedDrift.integral_cap_eq_mask t ρ hiR outcome
  have hd : DriftQuadraticVariation.drift (fun s => driftDifference a b S R s outcome) t =
      (∫ s, CIRPredictable.stoppingMask ρ s outcome * drift (S.process s outcome) ∂timeMeasure_T t) -
      (∫ s, CIRPredictable.stoppingMask ρ s outcome * drift (R.process s outcome) ∂timeMeasure_T t) := by
    simp only [DriftQuadraticVariation.drift, driftDifference, mul_sub]
    exact integral_sub (StoppedDrift.integrable_mask t ρ hiS outcome)
      (StoppedDrift.integrable_mask t ρ hiR outcome)
  rw [difference, ClippedStoppedEnergy.stoppedProcess_eq_cap,
    ClippedStoppedEnergy.stoppedProcess_eq_cap, hS _ hcap, hR _ hcap, hdS, hdR, hd,
    coefficientClass_eq_stopped_sub a b S R hx hy hF ha T, hn t ht]
  have hh := hs _ hcap
  dsimp [φ] at hh ⊢
  linarith


/-- A genuine smooth positive-part barrier. -/
def positiveBarrier (ε d : ℝ) : ℝ := SmoothAbsBarrier.value 0 ε d + d

theorem positiveBarrier_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (positiveBarrier ε) :=
  (SmoothAbsBarrier.value_contDiff 0 hε).add contDiff_id

theorem positiveBarrier_deriv {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    deriv (positiveBarrier ε) d = SmoothAbsBarrier.slope 0 ε d + 1 :=
  ((SmoothAbsBarrier.hasDerivAt_value 0 d hε).add (hasDerivAt_id d)).deriv

theorem positiveBarrier_second {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    iteratedDeriv 2 (positiveBarrier ε) d = SmoothAbsBarrier.curvature 0 ε d := by
  have hd : deriv (positiveBarrier ε) = fun y => SmoothAbsBarrier.slope 0 ε y + 1 :=
    funext (positiveBarrier_deriv hε)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd]
  exact ((SmoothAbsBarrier.hasDerivAt_slope 0 d hε).add_const 1).deriv

theorem max_le_positiveBarrier (ε d : ℝ) : max d 0 ≤ positiveBarrier ε d := by
  have h := SmoothAbsBarrier.abs_sub_le_value 0 ε d
  simp only [sub_zero] at h
  unfold positiveBarrier
  exact max_le (by linarith [abs_nonneg d])
    (by linarith [neg_abs_le d])

theorem positiveBarrier_le_epsilon {ε d : ℝ} (hε : 0 ≤ ε) (hd : d ≤ 0) :
    positiveBarrier ε d ≤ ε := by
  have h := SmoothAbsBarrier.value_le_abs_add 0 d hε
  simp only [sub_zero, abs_of_nonpos hd] at h
  unfold positiveBarrier
  linarith

theorem barrier_drift_le {ε d : ℝ} (hε : 0 < ε) :
    -(SmoothAbsBarrier.slope 0 ε d + 1) * d ≤ ε := by
  let v := SmoothAbsBarrier.value 0 ε d
  have hv : 0 < v := SmoothAbsBarrier.value_pos 0 d hε
  have habs : |d| ≤ v := by simpa only [sub_zero] using SmoothAbsBarrier.abs_sub_le_value 0 ε d
  have hupper : v ≤ |d| + ε := by simpa only [sub_zero] using SmoothAbsBarrier.value_le_abs_add 0 d hε.le
  have he : -(SmoothAbsBarrier.slope 0 ε d + 1) * d = (-d) * (d + v) / v := by
    simp only [SmoothAbsBarrier.slope, sub_zero]
    change -(d / v + 1) * d = (-d) * (d + v) / v
    field_simp [hv.ne']
  rw [he]
  apply (div_le_iff₀ hv).mpr
  by_cases hd : 0 ≤ d
  · have hnn : 0 ≤ d + v := by linarith
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) hnn).trans (by positivity)
  · have hd' : d ≤ 0 := le_of_lt (lt_of_not_ge hd)
    rw [abs_of_nonpos hd'] at habs hupper
    calc
      (-d) * (d + v) ≤ v * (d + v) := mul_le_mul_of_nonneg_right habs (by linarith)
      _ ≤ v * ε := mul_le_mul_of_nonneg_left (by linarith) hv.le
      _ = ε * v := mul_comm _ _

theorem barrier_curvature_mul_sq_le {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    SmoothAbsBarrier.curvature 0 ε d * d ^ 2 ≤ ε := by
  let v := SmoothAbsBarrier.value 0 ε d
  have hv : 0 < v := SmoothAbsBarrier.value_pos 0 d hε
  have hv2 : v ^ 2 = d ^ 2 + ε ^ 2 := by simpa only [sub_zero] using SmoothAbsBarrier.value_sq 0 ε d
  have he : ε ≤ v := SingletonOccupation.epsilon_le_value 0 d hε.le
  change ε ^ 2 / v ^ 3 * d ^ 2 ≤ ε
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hv 3)).mpr
  calc
    ε ^ 2 * d ^ 2 ≤ ε ^ 2 * v ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ ≤ ε * v ^ 3 := by
      have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ ε * v ^ 2 by positivity)
      nlinarith

/-- The actual local diffusion difference vanishes at a meeting point.
The smooth barrier generator is uniformly O(epsilon), including after stopping. -/
theorem positiveBarrier_generator_le {ε d m σ L : ℝ} (hε : 0 < ε)
    (hm : m = 0 ∨ m = 1) (hL : 0 ≤ L) (hσ : |σ| ≤ L * |d|) :
    deriv (positiveBarrier ε) d * (-m * d) +
      (1 / 2 : ℝ) * iteratedDeriv 2 (positiveBarrier ε) d * σ ^ 2 ≤
        ε * (1 + L ^ 2) := by
  rw [positiveBarrier_deriv hε, positiveBarrier_second hε]
  have hσ2 : σ ^ 2 ≤ L ^ 2 * d ^ 2 := by
    simpa only [mul_pow, sq_abs] using
      (sq_le_sq₀ (abs_nonneg σ) (mul_nonneg hL (abs_nonneg d))).mpr hσ
  have hcurv : SmoothAbsBarrier.curvature 0 ε d * σ ^ 2 ≤ L ^ 2 * ε := by
    calc
      _ ≤ SmoothAbsBarrier.curvature 0 ε d * (L ^ 2 * d ^ 2) :=
        mul_le_mul_of_nonneg_left hσ2 (SmoothAbsBarrier.curvature_nonneg _ _ _)
      _ = L ^ 2 * (SmoothAbsBarrier.curvature 0 ε d * d ^ 2) := by ring
      _ ≤ L ^ 2 * ε := mul_le_mul_of_nonneg_left (barrier_curvature_mul_sq_le hε d) (sq_nonneg L)
  have hd := barrier_drift_le (d := d) hε
  rcases hm with rfl | rfl <;> nlinarith [mul_nonneg hε.le (sq_nonneg L)]


def comparisonGenerator (ε : ℝ) (t : ℝ≥0) (outcome : Ω) : ℝ :=
  deriv (positiveBarrier ε) (difference a b S R t outcome) * driftDifference a b S R t outcome +
    (1 / 2 : ℝ) * iteratedDeriv 2 (positiveBarrier ε) (difference a b S R t outcome) *
      diffusionDifference a b S R t outcome ^ 2

theorem difference_measurable : Measurable (Function.uncurry (difference a b S R)) :=
  ((CIRPredictable.state_stronglyPredictable (difference_adapted a b S R)
    (difference_continuous a b S R)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).measurable

theorem driftDifference_measurable : Measurable (Function.uncurry (driftDifference a b S R)) :=
  (((driftDifference_adapted a b S R).isStronglyPredictable_of_leftContinuous
    (driftDifference_leftContinuous a b S R)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).measurable

theorem diffusionDifference_measurable : Measurable (Function.uncurry (diffusionDifference a b S R)) :=
  (((diffusionDifference_adapted a b S R).isStronglyPredictable_of_leftContinuous
    (diffusionDifference_leftContinuous a b S R)).mono
      (augFiltration (μ := μ) hBmeas).predictable_le_prod).measurable

theorem comparisonGenerator_integrable (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hF : 0 < F) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    Integrable (Function.uncurry (comparisonGenerator a b S R ε)) ((timeMeasure_T T).prod μ) := by
  have hb : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |driftDifference a b S R z.1 z.2| ≤ b - a :=
    ae_of_all _ fun z => driftDifference_bound a b S R hx hy z.1 z.2
  have hq : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      diffusionDifference a b S R z.1 z.2 ^ 2 ∈
        Icc (0 : ℝ) (((diffusionConstant F a : ℝ) * (b - a)) ^ 2) := by
    apply ae_of_all
    intro z
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _)
      (mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (hx.1.trans hx.2)))).mpr
      (diffusionDifference_bound a b S R hx hy hF ha z.1 z.2)
  have hg := SingletonOccupation.generator_integrable 0 hε
    (difference_measurable a b S R) (driftDifference_measurable a b S R)
    ((diffusionDifference_measurable a b S R).pow_const 2) hb hq
  have hi : Integrable (Function.uncurry (driftDifference a b S R)) ((timeMeasure_T T).prod μ) :=
    (integrable_const (b - a)).mono' (driftDifference_measurable a b S R).aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs, Function.uncurry_def] using hb)
  apply (hg.add hi).congr
  apply ae_of_all
  intro z
  simp only [Pi.add_apply, Function.uncurry_def, comparisonGenerator, positiveBarrier_deriv hε,
    positiveBarrier_second hε, SingletonOccupation.generator]
  ring

/-- The nonlinear formula is derived from the actual stopped raw class. -/
theorem barrier_formula (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (ha : 0 < a) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ (∫ outcome, M outcome ∂μ) = 0 ∧
      ∀ᵐ outcome ∂μ, positiveBarrier ε (difference a b S R T outcome) =
        positiveBarrier ε (x₀ - y₀) +
        (∫ t, comparisonGenerator a b S R ε t outcome ∂timeMeasure_T T) + M outcome := by
  have hab : 0 ≤ b - a := sub_nonneg.mpr (hx.1.trans hx.2)
  obtain ⟨ψ, _, he⟩ := CompactItoFormula.terminal_formula hB T hBmeas hBcont
    isOpen_univ (positiveBarrier_contDiff hε).contDiffOn
    (a := a - b) (b := b - a) (subset_univ _)
    (difference a b S R) (driftDifference a b S R) (diffusionDifference a b S R) (x₀ - y₀)
    (difference_adapted a b S R) (difference_continuous a b S R)
    (difference_range a b S R hx hy)
    (driftDifference_adapted a b S R) (driftDifference_leftContinuous a b S R)
    (diffusionDifference_adapted a b S R) (diffusionDifference_leftContinuous a b S R)
    hab (mul_nonneg (NNReal.coe_nonneg _) hab)
    (fun t _ outcome => driftDifference_bound a b S R hx hy t outcome)
    (fun t _ outcome => diffusionDifference_bound a b S R hx hy hF ha t outcome)
    (difference_equation a b S R hx hy hB hBcont hF ha T)
  refine ⟨itoIntegralCLM_T hB T hBmeas ψ,
    (Lp.memLp _).integrable (by norm_num), integral_itoIntegralCLM_T hB T hBmeas ψ, ?_⟩
  have hm := itoContinuousMod_modification hB T hBmeas hBcont ψ (t := T) le_rfl
  rw [itoProcessCLM_terminal_eq hB T hBmeas] at hm
  filter_upwards [he, hm] with outcome he hm
  simpa only [difference_zero, hm, comparisonGenerator] using he

theorem expected_barrier_identity (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (ha : 0 < a) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    (∫ outcome, positiveBarrier ε (difference a b S R T outcome) ∂μ) =
      positiveBarrier ε (x₀ - y₀) +
        ∫ z, comparisonGenerator a b S R ε z.1 z.2 ∂(timeMeasure_T T).prod μ := by
  obtain ⟨M, hM, hMzero, he⟩ := barrier_formula a b S R hx hy hB hBcont hF ha T hε
  have hg := comparisonGenerator_integrable a b S R hx hy hF ha hε T
  have hi : Integrable (fun outcome =>
      ∫ t, comparisonGenerator a b S R ε t outcome ∂timeMeasure_T T) μ := by
    simpa only [Function.uncurry_def] using hg.integral_prod_right
  have hc : Integrable (fun outcome => positiveBarrier ε (x₀ - y₀) +
      ∫ t, comparisonGenerator a b S R ε t outcome ∂timeMeasure_T T) μ :=
    (integrable_const _).add hi
  rw [integral_congr_ae he, integral_add hc hM,
    integral_add (integrable_const _) hi, hMzero, add_zero]
  simp only [integral_const, probReal_univ, one_smul]
  exact congrArg (fun v => positiveBarrier ε (x₀ - y₀) + v)
    (by simpa only [Function.uncurry_def] using (integral_prod_symm _ hg).symm)

theorem positive_part_integrable (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b) (T : ℝ≥0) :
    Integrable (fun outcome => max (difference a b S R T outcome) 0) μ := by
  have hm : Measurable (difference a b S R T) :=
    (difference_measurable a b S R).comp (measurable_const.prodMk measurable_id)
  apply (integrable_const (b - a)).mono' (hm.max measurable_const).aestronglyMeasurable
  apply ae_of_all
  intro outcome
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (difference_abs_le a b S R hx hy T outcome))
    (sub_nonneg.mpr (hx.1.trans hx.2))

theorem positive_part_expectation_le (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (ha : 0 < a) (hxy : x₀ ≤ y₀) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    (∫ outcome, max (difference a b S R T outcome) 0 ∂μ) ≤
      ε * (1 + (1 + (diffusionConstant F a : ℝ) ^ 2) * ((timeMeasure_T T).prod μ).real univ) := by
  have hg := comparisonGenerator_integrable a b S R hx hy hF ha hε T
  have hm : Measurable (difference a b S R T) :=
    (difference_measurable a b S R).comp (measurable_const.prodMk measurable_id)
  have hiD : Integrable (difference a b S R T) μ :=
    (integrable_const (b - a)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun outcome => by simpa only [Real.norm_eq_abs] using
        (difference_abs_le a b S R hx hy T outcome))
  have hiabs := SingletonOccupation.terminal_integrable 0 hε hm
    (ae_of_all μ fun outcome => by simpa only [sub_zero] using
      (difference_abs_le a b S R hx hy T outcome))
  have hi : Integrable (fun outcome => positiveBarrier ε (difference a b S R T outcome)) μ :=
    hiabs.add hiD
  calc
    _ ≤ ∫ outcome, positiveBarrier ε (difference a b S R T outcome) ∂μ :=
      integral_mono (positive_part_integrable a b S R hx hy T) hi
        (fun outcome => max_le_positiveBarrier ε _)
    _ = _ := expected_barrier_identity a b S R hx hy hB hBcont hF ha T hε
    _ ≤ ε + ∫ _z : ℝ≥0 × Ω, ε * (1 + (diffusionConstant F a : ℝ) ^ 2)
        ∂(timeMeasure_T T).prod μ := by
      apply add_le_add (positiveBarrier_le_epsilon hε.le (sub_nonpos.mpr hxy))
      apply integral_mono hg (integrable_const _)
      intro z
      dsimp only [Function.uncurry_def, comparisonGenerator]
      rw [driftDifference_eq]
      exact positiveBarrier_generator_le hε
        (SingletonOccupation.stoppingMask_zero_or_one ρ z.1 z.2) (NNReal.coe_nonneg _)
        (diffusionDifference_lipschitz a b S R hx hy hF ha z.1 z.2)
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

/-- The smooth barriers force zero positive-part expectation at every time. -/
theorem positive_part_expectation_zero (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (ha : 0 < a) (hxy : x₀ ≤ y₀) (T : ℝ≥0) :
    (∫ outcome, max (difference a b S R T outcome) 0 ∂μ) = 0 := by
  let E := ∫ outcome, max (difference a b S R T outcome) 0 ∂μ
  let C := 1 + (1 + (diffusionConstant F a : ℝ) ^ 2) * ((timeMeasure_T T).prod μ).real univ
  have hC : 0 < C := by dsimp [C]; positivity
  have hE : 0 ≤ E := integral_nonneg fun _ => le_max_right _ _
  apply le_antisymm _ hE
  by_contra hn
  have hEp : 0 < E := lt_of_not_ge hn
  have hbound := positive_part_expectation_le a b S R hx hy hB hBcont hF ha hxy T
    (ε := E / (2 * C)) (div_pos hEp (mul_pos (by norm_num : (0 : ℝ) < 2) hC))
  change E ≤ E / (2 * C) * C at hbound
  have heq : E / (2 * C) * C = E / 2 := by field_simp [hC.ne']
  rw [heq] at hbound
  linarith

/-- Comparison holds on one event for all stopped times, including the exit boundary. -/
theorem stopped_comparison (hx : x₀ ∈ Icc a b) (hy : y₀ ∈ Icc a b)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (ha : 0 < a) (hxy : x₀ ≤ y₀) :
    ∀ᵐ outcome ∂μ, ∀ t : ℝ≥0,
      stoppedProcess S.process ρ t outcome ≤ stoppedProcess R.process ρ t outcome := by
  have he (t : ℝ≥0) : (fun outcome => max (difference a b S R t outcome) 0) =ᵐ[μ]
      fun _ => (0 : ℝ) := by
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => le_max_right _ _)
      (positive_part_integrable a b S R hx hy t)).mp
      (positive_part_expectation_zero a b S R hx hy hB hBcont hF ha hxy t)
  have hc : ∀ᵐ outcome ∂μ, Continuous fun t => max (difference a b S R t outcome) 0 :=
    ae_of_all _ fun outcome => (difference_continuous a b S R outcome).max continuous_const
  have hzero : ∀ᵐ outcome ∂μ, Continuous fun _ : ℝ≥0 => (0 : ℝ) := ae_of_all _ fun _ => continuous_const
  filter_upwards [indistinguishable_of_modification hc hzero he] with outcome hh t
  have h := le_max_left (difference a b S R t outcome) 0
  rw [hh t] at h
  exact sub_nonpos.mp h


/-- Positive continuous paths exhaust the common compact intervals pathwise,
without a moment or nonexplosion assumption. -/
theorem common_exits_unbounded (T : ℝ≥0) (outcome : Ω) :
    ∃ n : ℕ, (T : WithTop ℝ≥0) < commonExit
      (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) S.process R.process outcome := by
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (0 : ℝ≥0) T).Nonempty from ⟨0, le_rfl, bot_le⟩)
    (((S.continuous outcome).min (R.continuous outcome)).continuousOn)
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ≥0) T).Nonempty from ⟨0, le_rfl, bot_le⟩)
    (((S.continuous outcome).max (R.continuous outcome)).continuousOn)
  obtain ⟨n, hnlow, hnupper⟩ := CIRPositiveUniqueness.exists_interval_contains (x := x₀)
    (M := max (S.process r outcome) (R.process r outcome))
    (lt_min (S.positive s outcome) (R.positive s outcome))
  have hS : ∀ t : ℝ≥0, t ≤ T → S.process t outcome ∈ Ioo
      (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) := by
    intro t ht
    exact ⟨(hnlow.trans_le (hmin ⟨bot_le, ht⟩)).trans_le (min_le_left _ _),
      (le_max_left _ _).trans_lt ((hmax ⟨bot_le, ht⟩).trans_lt hnupper)⟩
  have hR : ∀ t : ℝ≥0, t ≤ T → R.process t outcome ∈ Ioo
      (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) := by
    intro t ht
    exact ⟨(hnlow.trans_le (hmin ⟨bot_le, ht⟩)).trans_le (min_le_right _ _),
      (le_max_right _ _).trans_lt ((hmax ⟨bot_le, ht⟩).trans_lt hnupper)⟩
  refine ⟨n, lt_min ?_ ?_⟩
  · apply lt_of_not_ge
    intro hexit
    obtain ⟨t, ht, hboundary⟩ := (CIRExitTimes.exitTime_le_iff S.continuous T outcome).mp hexit
    exact (CIRExitTimes.not_mem_boundaryTarget.mpr (hS t ht)) hboundary
  · apply lt_of_not_ge
    intro hexit
    obtain ⟨t, ht, hboundary⟩ := (CIRExitTimes.exitTime_le_iff R.continuous T outcome).mp hexit
    exact (CIRExitTimes.not_mem_boundaryTarget.mpr (hR t ht)) hboundary

/-- Ordered deterministic initial states give ordered paths on one common
probability-one event for every time, in the actual raw-L2 CIR solution class. -/
theorem comparison (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (hxy : x₀ ≤ y₀) :
    ∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, S.process t outcome ≤ R.process t outcome := by
  have hn (n : ℕ) : ∀ᵐ outcome ∂μ,
      x₀ ∈ Icc (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) →
      y₀ ∈ Icc (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) →
      ∀ t : ℝ≥0,
      stoppedProcess S.process (commonExit (CIRLocalization.lower x₀ n)
        (CIRLocalization.upper x₀ n) S.process R.process) t outcome ≤
      stoppedProcess R.process (commonExit (CIRLocalization.lower x₀ n)
        (CIRLocalization.upper x₀ n) S.process R.process) t outcome := by
    by_cases hx : x₀ ∈ Icc (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n)
    · by_cases hy : y₀ ∈ Icc (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n)
      · exact (stopped_comparison _ _ S R hx hy hB hBcont hF
          (CIRLocalization.lower_pos x₀ n) hxy).mono fun _ h _ _ => h
      · exact ae_of_all _ fun _ _ h => (hy h).elim
    · exact ae_of_all _ fun _ h => (hx h).elim
  filter_upwards [ae_all_iff.mpr hn] with outcome hh t
  obtain ⟨n, hn⟩ := common_exits_unbounded S R t outcome
  have hS0 := CIRExitTimes.inside_before_exit (X := S.process) (t := 0)
    (lt_of_le_of_lt (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ t from bot_le)
      (hn.trans_le (min_le_left _ _)))
  have hR0 := CIRExitTimes.inside_before_exit (X := R.process) (t := 0)
    (lt_of_le_of_lt (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ t from bot_le)
      (hn.trans_le (min_le_right _ _)))
  have hx : x₀ ∈ Icc (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) := by
    rw [S.initial outcome] at hS0
    exact ⟨hS0.1.le, hS0.2.le⟩
  have hy : y₀ ∈ Icc (CIRLocalization.lower x₀ n) (CIRLocalization.upper x₀ n) := by
    rw [R.initial outcome] at hR0
    exact ⟨hR0.1.le, hR0.2.le⟩
  simpa only [stoppedProcess_eq_before hn.le] using hh n hx hy t

/-- The actual constructed-solution interface inherits same-driver comparison. -/
theorem constructed_comparison
    (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀)
    (R : CIRConstructedProcess.Solution (μ := μ) hBmeas F y₀)
    (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (hxy : x₀ ≤ y₀) :
    ∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, S.process t outcome ≤ R.process t outcome :=
  comparison (CIRPositiveUniqueness.ofConstructed S) (CIRPositiveUniqueness.ofConstructed R)
    hB hBcont hF hxy

/-- Exact expected distance follows from proved comparison and the genuine
CIR mean fields. No comparison or contraction estimate is assumed. -/
theorem constructed_integral_abs_sub_eq
    (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x₀)
    (R : CIRConstructedProcess.Solution (μ := μ) hBmeas F y₀)
    (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hF : 0 < F) (t : ℝ≥0) :
    (∫ outcome, |S.process t outcome - R.process t outcome| ∂μ) =
      Real.exp (-(t : ℝ)) * |x₀ - y₀| := by
  rcases le_total x₀ y₀ with hxy | hyx
  · have he : (fun outcome => |S.process t outcome - R.process t outcome|) =ᵐ[μ]
        fun outcome => R.process t outcome - S.process t outcome := by
      filter_upwards [constructed_comparison S R hB hBcont hF hxy] with outcome hh
      rw [abs_of_nonpos (sub_nonpos.mpr (hh t))]
      ring
    rw [integral_congr_ae he, integral_sub (R.integrable t) (S.integrable t),
      R.mean, S.mean, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · have he : (fun outcome => |S.process t outcome - R.process t outcome|) =ᵐ[μ]
        fun outcome => S.process t outcome - R.process t outcome := by
      filter_upwards [constructed_comparison R S hB hBcont hF hyx] with outcome hh
      exact abs_of_nonneg (sub_nonneg.mpr (hh t))
    rw [integral_congr_ae he, integral_sub (S.integrable t) (R.integrable t),
      S.mean, R.mean, abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

end ItoPort.CIRComparison
