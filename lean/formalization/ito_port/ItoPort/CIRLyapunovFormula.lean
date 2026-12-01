import ItoPort.CompactItoFormula
import ItoPort.CIRUnclippedPath
import ItoPort.CIRGlobalClippingFamily
import ItoPort.CIRLyapunovNoise
import ItoPort.CIRLocalStopped
import ItoPort.ItoPartitionApproximation
import ItoPort.AugmentedStoppedProcess
import ItoPort.DriftQuadraticVariation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The actual stopped CIR Lyapunov formula and expectation bound

All data below belong to an actual global clipped solution stopped at its own
exit from a positive interval. Compact range, adaptedness, left continuity,
bounds, and raw coefficient identities are derived from that solution. The
Lyapunov function is genuinely C² on the positive half-line. The proved compact
Itô formula identifies the noise with the existing Lyapunov raw class and the
drift with the actual CIR generator. Centering and the generator inequality then
discharge the canonical stopped Lyapunov bound. No nonlinear Itô identity or
stopped Lyapunov expectation estimate is an input.
-/

noncomputable section
namespace ItoPort.CIRLyapunovFormula

open MeasureTheory ProbabilityTheory Set Filter
open CIRExitTimes CIRLocalCoefficients CIRPredictable
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open Switching.GammaLyapunov
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F a b x : ℝ}
  (S : AllTimeClippedSolution.GlobalSolution (μ := μ) hBmeas (clippedDrift a b) (clippedDiffusion F a b) x)

/-- The actual path stopped at its own localization exit. -/
def state : ℝ≥0 → Ω → ℝ := stoppedState a b S.process

/-- The actual endpoint-inclusive stopped drift. -/
def driftCoefficient : ℝ≥0 → Ω → ℝ := CIRStoppedMean.driftIntegrand a b S.process

/-- The actual endpoint-inclusive stopped square-root coefficient. -/
def diffusionCoefficient (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppingMask (exitTime a b S.process) t ω * diffusion F (state S t ω)

theorem initial_mem (hx : x ∈ Icc a b) (ω : Ω) : S.process 0 ω ∈ Icc a b := by
  rw [S.initial ω]
  exact hx

theorem state_continuous (ω : Ω) : Continuous (fun t => state S t ω) :=
  stoppedState_continuous a b S.continuous ω

theorem state_adapted : StronglyAdapted (augFiltration (μ := μ) hBmeas) (state S) :=
  stoppedState_stronglyAdapted a b S.adapted S.continuous

theorem state_mem (hx : x ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    state S t ω ∈ Icc a b :=
  stoppedState_mem_Icc S.continuous (initial_mem S hx ω) t

theorem state_positive (ha : 0 < a) (hx : x ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    0 < state S t ω := ha.trans_le (state_mem S hx t ω).1

theorem state_zero (ω : Ω) : state S 0 ω = x := by
  rw [state, CIRStoppedCoefficients.stoppedState_eq_before (show
    ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ exitTime a b S.process ω from bot_le), S.initial ω]

theorem driftCoefficient_adapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (driftCoefficient S) := by
  intro t
  exact (stoppingMask_stronglyAdapted
    (exitTime_isStoppingTime a b S.adapted S.continuous) t).mul
      (stronglyMeasurable_const.sub (state_adapted S t))

theorem diffusionCoefficient_adapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas) (diffusionCoefficient S) := by
  have hc : Continuous (diffusion F) := by unfold diffusion; fun_prop
  intro t
  exact (stoppingMask_stronglyAdapted
    (exitTime_isStoppingTime a b S.adapted S.continuous) t).mul
      (hc.comp_stronglyMeasurable (state_adapted S t))

theorem driftCoefficient_leftContinuous (ω : Ω) :
    IsLeftContinuous (fun t => driftCoefficient S t ω) := by
  intro t
  exact (stoppingMask_leftContinuous (exitTime a b S.process) ω t).mul
    (continuous_const.sub (state_continuous S ω)).continuousWithinAt

theorem diffusionCoefficient_leftContinuous (ω : Ω) :
    IsLeftContinuous (fun t => diffusionCoefficient S t ω) := by
  have hc : Continuous (diffusion F) := by unfold diffusion; fun_prop
  intro t
  exact (stoppingMask_leftContinuous (exitTime a b S.process) ω t).mul
    (hc.comp (state_continuous S ω)).continuousWithinAt

theorem driftCoefficient_abs_le (ha : 0 < a) (hx : x ∈ Icc a b)
    (t : ℝ≥0) (ω : Ω) : |driftCoefficient S t ω| ≤ 1 + |b| :=
  CIRStoppedMean.abs_driftIntegrand_le ha S.continuous (initial_mem S hx) t ω

theorem diffusionCoefficient_abs_le (hF : 0 < F) (hx : x ∈ Icc a b)
    (t : ℝ≥0) (ω : Ω) : |diffusionCoefficient S t ω| ≤ diffusion F b := by
  have hd : diffusion F (state S t ω) ≤ diffusion F b := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (state_mem S hx t ω).2 (by norm_num)) hF.le
  unfold diffusionCoefficient stoppingMask
  split_ifs
  · simpa only [one_mul, diffusion, abs_of_nonneg (Real.sqrt_nonneg _)] using hd
  · simpa only [zero_mul, abs_zero, diffusion] using Real.sqrt_nonneg (2 * b / F)

/-- The same actual raw coefficient class consumed by the compact Itô formula. -/
def coefficientClass (hF : 0 < F) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  ItoPartitionApproximation.coefficientClass T hBmeas (diffusionCoefficient S)
    (diffusionCoefficient_adapted S) (diffusionCoefficient_leftContinuous S)
    (fun t _ ω => diffusionCoefficient_abs_le S hF hx t ω)

theorem coefficientClass_coe (hF : 0 < F) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    ⇑(coefficientClass S hF hx T) =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry (diffusionCoefficient S) :=
  ItoPartitionApproximation.coefficientClass_ae_eq T hBmeas (diffusionCoefficient S)
    (diffusionCoefficient_adapted S) (diffusionCoefficient_leftContinuous S)
    (fun t _ ω => diffusionCoefficient_abs_le S hF hx t ω)

/-- Equality is proved in the actual raw L² space through ordinary product-a.e.
representative identities. -/
theorem coefficientClass_eq_exitClass (hF : 0 < F) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    coefficientClass S hF hx T =
      CIRLocalStopped.exitClass a b hBmeas S.adapted S.continuous T (S.diffusion T) := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  exact (coefficientClass_coe S hF hx T).trans
    (CIRLocalStopped.exitClass_coe F a b hBmeas S.adapted S.continuous
      (initial_mem S hx) T (S.diffusion T) (S.coefficient T)).symm

/-- The actual state equation, simultaneously at every time of the horizon.
Both stopping identities are proved identities of the original integral. -/
theorem state_equation (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → state S t ω = x +
      DriftQuadraticVariation.drift (fun s => driftCoefficient S s ω) t +
      itoContinuousMod T hBmeas (coefficientClass S hF hx T) t ω := by
  have hn := AugmentedStoppedProcess.continuousMod_augStopLp_cap hB T hBmeas hBcont
    (exitTime_isStoppingTime a b S.adapted S.continuous) (S.diffusion T)
  filter_upwards [S.equation T, hn] with ω he hn t ht
  have hi : Integrable (fun s => clippedDrift a b (S.process s ω)) (timeMeasure_T t) :=
    ((clippedDrift_lipschitz a b).continuous.comp
      (S.continuous ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hd := StoppedDrift.integral_cap_eq_mask t (exitTime a b S.process) hi ω
  rw [CIRStoppedCoefficients.integral_masked_clippedDrift_eq S.continuous
    (initial_mem S hx)] at hd
  rw [state, CIRStoppedCoefficients.stoppedState_eq_at_cap,
    he _ ((StoppingApproximation.cap_le t (exitTime a b S.process) ω).trans ht),
    hd, coefficientClass_eq_exitClass S hF hx T]
  change x + CIRStoppedMean.stoppedDrift a b S.process t ω +
    itoContinuousMod T hBmeas (S.diffusion T)
      (StoppingApproximation.cap t (exitTime a b S.process) ω) ω =
    x + CIRStoppedMean.stoppedDrift a b S.process t ω +
    itoContinuousMod T hBmeas
      (CIRLocalStopped.exitClass a b hBmeas S.adapted S.continuous T (S.diffusion T)) t ω
  exact congrArg (fun y => x + CIRStoppedMean.stoppedDrift a b S.process t ω + y)
    (hn t ht).symm

/-- Genuine C² regularity on an open neighborhood of every positive compact range. -/
theorem lyapunov_contDiffOn : ContDiffOn ℝ 2 lyapunov (Ioi 0) := by
  intro y hy
  exact (contDiffAt_id.sub (Real.contDiffAt_log.mpr hy.ne')).contDiffWithinAt

theorem interval_subset_positive (ha : 0 < a) : Icc a b ⊆ Ioi (0 : ℝ) :=
  fun _ hy => ha.trans_le hy.1

/-- The nonlinear formula's literal first-derivative noise coefficient is
precisely the existing stopped Lyapunov coefficient. -/
theorem noise_coefficient_eq (ha : 0 < a) (hx : x ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    deriv lyapunov (state S t ω) * diffusionCoefficient S t ω =
      CIRLyapunovNoise.coefficient F a b S.process t ω := by
  rw [CIRLyapunovNoise.coefficient_eq_deriv ha S.continuous (initial_mem S hx)]
  unfold diffusionCoefficient state
  ring

/-- The full deterministic term from the nonlinear formula is exactly the
actual stopped CIR generator. -/
theorem generator_coefficient_eq (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b)
    (t : ℝ≥0) (ω : Ω) :
    deriv lyapunov (state S t ω) * driftCoefficient S t ω +
      (1 / 2 : ℝ) * iteratedDeriv 2 lyapunov (state S t ω) *
        diffusionCoefficient S t ω ^ 2 =
      CIRStoppedLyapunov.stoppedGenerator F a b S.process t ω := by
  have hp := state_positive S ha hx t ω
  have hd : iteratedDeriv 2 lyapunov = deriv (deriv lyapunov) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd]
  unfold driftCoefficient CIRStoppedMean.driftIntegrand diffusionCoefficient
    CIRStoppedLyapunov.stoppedGenerator stoppingMask
  split_ifs
  · simp only [one_mul, state, diffusion]
    rw [Real.sq_sqrt (show 0 ≤ 2 * stoppedState a b S.process t ω / F from
      div_nonneg (mul_nonneg (by norm_num) hp.le) hF.le)]
    unfold Switching.GeneratorIdentity.generator
    ring
  · simp

/-- The nonlinear Itô formula now follows from the proved compact-state theorem.
The returned noise class is identified with the already constructed literal
stopped Lyapunov coefficient; no change-of-variables identity is assumed. -/
theorem lyapunov_formula (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, lyapunov (state S T ω) = lyapunov x +
      CIRStoppedLyapunov.driftIntegral F a b S.process T ω +
      itoIntegralCLM_T hB T hBmeas
        (CIRLyapunovNoise.rawClass hF ha hBmeas S.adapted S.continuous
          (initial_mem S hx) T) ω := by
  obtain ⟨ψ, hψ, hformula⟩ := CompactItoFormula.terminal_formula hB T hBmeas hBcont
    isOpen_Ioi lyapunov_contDiffOn (interval_subset_positive (b := b) ha)
    (state S) (driftCoefficient S) (diffusionCoefficient S) x
    (state_adapted S) (state_continuous S) (state_mem S hx)
    (driftCoefficient_adapted S) (driftCoefficient_leftContinuous S)
    (diffusionCoefficient_adapted S) (diffusionCoefficient_leftContinuous S)
    (show 0 ≤ 1 + |b| by positivity) (Real.sqrt_nonneg (2 * b / F))
    (fun t _ ω => driftCoefficient_abs_le S ha hx t ω)
    (fun t _ ω => diffusionCoefficient_abs_le S hF hx t ω)
    (state_equation S hB hBcont hF hx T)
  have heψ : ψ = CIRLyapunovNoise.rawClass hF ha hBmeas S.adapted S.continuous
      (initial_mem S hx) T := by
    apply Lp.ext
    apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
      (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    filter_upwards [hψ, CIRLyapunovNoise.rawClass_coe hF ha hBmeas
      S.adapted S.continuous (initial_mem S hx) T] with z hz hr
    rw [hz, hr]
    exact noise_coefficient_eq S ha hx z.1 z.2
  rw [heψ] at hformula
  have hm := itoContinuousMod_modification hB T hBmeas hBcont
    (CIRLyapunovNoise.rawClass hF ha hBmeas S.adapted S.continuous
      (initial_mem S hx) T) (t := T) le_rfl
  rw [itoProcessCLM_terminal_eq hB T hBmeas] at hm
  filter_upwards [hformula, hm] with ω hf hm
  rw [state_zero S ω, hm] at hf
  have hd : (∫ s, deriv lyapunov (state S s ω) * driftCoefficient S s ω +
      (1 / 2 : ℝ) * iteratedDeriv 2 lyapunov (state S s ω) *
        diffusionCoefficient S s ω ^ 2 ∂timeMeasure_T T) =
      CIRStoppedLyapunov.driftIntegral F a b S.process T ω := by
    apply integral_congr_ae
    exact ae_of_all _ (fun s => generator_coefficient_eq S hF ha hx s ω)
  rwa [hd] at hf

/-- The actual stopped Lyapunov expectation estimate has no Itô-formula or
expectation-bound hypothesis: both the formula and centering are proved. -/
theorem expected_lyapunov_le (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 1 < F) (ha : 0 < a) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    (∫ ω, lyapunov (state S T ω) ∂μ) ≤ lyapunov x + 2 * T :=
  CIRStoppedLyapunov.expected_lyapunov_le_of_stoppedIto hF ha S.adapted S.continuous
    (initial_mem S hx) hB T hBmeas
    (CIRLyapunovNoise.rawClass (lt_trans zero_lt_one hF) ha hBmeas S.adapted
      S.continuous (initial_mem S hx) T)
    (lyapunov_formula S hB hBcont (lt_trans zero_lt_one hF) ha hx T)

/-- The previously explicit bound for the actual canonical all-time clipped
family is discharged using the proved nonlinear Itô formula at every horizon. -/
theorem stoppedLyapunovBound (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    CIRUnclippedPath.StoppedLyapunovBound hB hBmeas hBcont F x hF hx := by
  intro m n
  exact expected_lyapunov_le
    (CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx n)
    hB hBcont hF (CIRLocalization.lower_pos x n)
    ⟨(CIRLocalization.initial_mem_interval hx n).1.le,
      (CIRLocalization.initial_mem_interval hx n).2.le⟩ m

end ItoPort.CIRLyapunovFormula
