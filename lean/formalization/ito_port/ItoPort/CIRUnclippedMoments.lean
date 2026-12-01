import ItoPort.CIRUnclippedPath
import ItoPort.CIRLocalStopped
import ItoPort.CIRTimeBridge
import ItoPort.SwitchingRewardIntegrability

/-!
# Conditional first moments of the actual patched localized process

The actual global clipped solutions already carry genuine finite-horizon
Itô equations and raw diffusion classes. Stopping those equations gives
integrability and the coarse bound `E[X stopped] ≤ x + T`, without a moment
hypothesis. Local path agreement and equality of actual exits identify these
stopped states with those of `CIRUnclippedPath.process`.

The unresolved `CIRUnclippedPath.StoppedLyapunovBound` remains an explicit
hypothesis. It supplies the common-event unbounded exits needed for Fatou.
Conditional on this bound, Fatou proves slice L¹ and `E[X_T] ≤ x + T`;
Tonelli then proves finite-horizon time × probability L¹. The real-time
bridge and the actual finite-menu running reward consume these proved moments.

This does not prove the stopped Lyapunov estimate, the unclipped SDE equation,
or the exact CIR mean formula. No desired state moment or running-reward
integrability is an input.
-/

noncomputable section

namespace ItoPort.CIRUnclippedMoments

open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalization CIRExitTimes
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx
local notation "τ" => CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx

/-- The stopped moment is derived from each constructed global clipped
solution's actual finite-prefix equation, with no Lyapunov assumption. -/
theorem clipped_stopped_integrable_and_mean_le (T : ℝ≥0) (n : ℕ) :
    Integrable (CIRUnclippedPath.stopped hB hBmeas hBcont F x hF hx T n) μ ∧
      (∫ ω, CIRUnclippedPath.stopped hB hBmeas hBcont F x hF hx T n ω ∂μ) ≤ x + T := by
  have hinit : ∀ ω, (S n).process 0 ω ∈ Icc (lower x n) (upper x n) := by
    intro ω
    exact ⟨(CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω).1.le,
      (CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω).2.le⟩
  have heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → (S n).process t ω = x +
      (∫ s in Ioc (0 : ℝ≥0) t,
        CIRLocalCoefficients.clippedDrift (lower x n) (upper x n) ((S n).process s ω)
          ∂timeMeasure) + itoContinuousMod T hBmeas ((S n).diffusion T) t ω := by
    filter_upwards [(S n).equation T] with ω hω t ht
    simpa only [timeMeasure_T] using hω t ht
  exact CIRLocalStopped.stopped_integrable_and_mean_le hB T hBmeas hBcont
    (lower_pos x n) (S n).adapted (S n).continuous hinit ((S n).diffusion T) heq

variable (hbound : CIRUnclippedPath.StoppedLyapunovBound hB hBmeas hBcont F x hF hx)

include hbound

/-- Actual stopped patched paths agree with the actual stopped clipped paths.
Both the exit equality and the endpoint agreement are used. -/
theorem stopped_eq_ae (T : ℝ≥0) (n : ℕ) :
    stoppedState (lower x n) (upper x n) X T =ᵐ[μ]
      CIRUnclippedPath.stopped hB hBmeas hBcont F x hF hx T n := by
  filter_upwards [CIRUnclippedPath.exit_eq_ae hB hBmeas hBcont F x hF hx hbound,
    CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hbound]
      with ω hexit hagree
  change stoppedState (lower x n) (upper x n) X T ω =
    stoppedState (lower x n) (upper x n) (S n).process T ω
  rw [CIRStoppedCoefficients.stoppedState_eq_at_cap,
    CIRStoppedCoefficients.stoppedState_eq_at_cap]
  have hcap : StoppingApproximation.cap T
      (exitTime (lower x n) (upper x n) X) ω = StoppingApproximation.cap T (τ n) ω := by
    unfold StoppingApproximation.cap
    rw [hexit n]
  rw [hcap]
  apply hagree n
  rw [StoppingApproximation.coe_cap]
  exact min_le_left _ _

/-- The genuine stopped mean estimate transfers to the patched process. -/
theorem stopped_integrable_and_mean_le (T : ℝ≥0) (n : ℕ) :
    Integrable (stoppedState (lower x n) (upper x n) X T) μ ∧
      (∫ ω, stoppedState (lower x n) (upper x n) X T ω ∂μ) ≤ x + T := by
  have he := stopped_eq_ae hB hBmeas hBcont F x hF hx hbound T n
  have hm := clipped_stopped_integrable_and_mean_le hB hBmeas hBcont F x hF hx T n
  refine ⟨hm.1.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  exact hm.2

/-- The unbounded times are the canonical exits of the actual patched process. -/
theorem process_exits_unbounded_ae :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n,
      (T : WithTop ℝ≥0) < exitTime (lower x n) (upper x n) X ω := by
  filter_upwards [CIRUnclippedPath.exits_unbounded_ae hB hBmeas hBcont F x hF hx hbound,
    CIRUnclippedPath.exit_eq_ae hB hBmeas hBcont F x hF hx hbound]
      with ω hunbounded hexit T
  obtain ⟨n, hn⟩ := hunbounded T
  exact ⟨n, by rw [hexit n]; exact hn⟩

/-- Fatou supplies actual slice integrability and the coarse first moment.
Neither conclusion is an assumption. -/
theorem process_integrable_and_mean_le (T : ℝ≥0) :
    Integrable (X T) μ ∧ (∫ ω, X T ω ∂μ) ≤ x + T :=
  CIRMomentBootstrap.integrable_and_mean_le_of_stopped hx
    (CIRUnclippedPath.process_adapted hB hBmeas hBcont F x hF hx hbound)
    (CIRUnclippedPath.process_continuous hB hBmeas hBcont F x hF hx)
    (CIRUnclippedPath.process_zero hB hBmeas hBcont F x hF hx)
    (process_exits_unbounded_ae hB hBmeas hBcont F x hF hx hbound) T
    (fun n => (stopped_integrable_and_mean_le hB hBmeas hBcont F x hF hx hbound T n).2)

/-- The actual patched process is predictable for the same augmented filtration. -/
theorem process_stronglyPredictable :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas) X :=
  CIRPredictable.state_stronglyPredictable
    (CIRUnclippedPath.process_adapted hB hBmeas hBcont F x hF hx hbound)
    (CIRUnclippedPath.process_continuous hB hBmeas hBcont F x hF hx)

/-- Ordinary joint measurability follows from actual adaptedness and continuity. -/
theorem process_measurable : Measurable (Function.uncurry X) :=
  (CIRPredictable.stronglyMeasurable_uncurry
    (process_stronglyPredictable hB hBmeas hBcont F x hF hx hbound)).measurable

/-- Tonelli gives the actual finite-horizon product L¹ required by reward
integrability and finite-horizon stochastic-integrand estimates. -/
theorem process_integrable_prod (T : ℝ≥0) :
    Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ) := by
  apply CIRIntegrandL2.integrable_source_of_integral_bound
    (C := x + T) (process_measurable hB hBmeas hBcont F x hF hx hbound)
  · intro t _ ω
    exact (CIRUnclippedPath.process_positive hB hBmeas hBcont F x hF hx t ω).le
  · intro t _
    exact (process_integrable_and_mean_le hB hBmeas hBcont F x hF hx hbound t).1
  · intro t ht
    apply (process_integrable_and_mean_le hB hBmeas hBcont F x hF hx hbound t).2.trans
    exact add_le_add le_rfl (show (t : ℝ) ≤ T from ht.2)

/-- A finite coarse product first-moment bound follows from the same slices. -/
theorem integral_process_prod_le (T : ℝ≥0) :
    (∫ z, X z.1 z.2 ∂(timeMeasure_T T).prod μ) ≤ (x + T) * T := by
  apply CIRIntegrandL2.integral_source_le
    (process_integrable_prod hB hBmeas hBcont F x hF hx hbound T)
  intro t ht
  apply (process_integrable_and_mean_le hB hBmeas hBcont F x hF hx hbound t).2.trans
  exact add_le_add le_rfl (show (t : ℝ) ≤ T from ht.2)

/-- Real-time extension has integrable slices, including its constant negative-time part. -/
theorem extendProcess_integrable_slice (t : ℝ) :
    Integrable (CIRTimeBridge.extendProcess X t) μ :=
  (process_integrable_and_mean_le hB hBmeas hBcont F x hF hx hbound t.toNNReal).1

/-- The coarse first moment in the real-time convention, for nonnegative time. -/
theorem extendProcess_mean_le {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, CIRTimeBridge.extendProcess X t ω ∂μ) ≤ x + t := by
  simpa only [CIRTimeBridge.extendProcess, Real.coe_toNNReal _ ht] using
    (process_integrable_and_mean_le hB hBmeas hBcont F x hF hx hbound t.toNNReal).2

/-- The actual real-time occupation source also has finite first moment. -/
theorem extendProcess_integrable_prod (T : ℝ) (hT : 0 ≤ T) :
    Integrable (Function.uncurry (CIRTimeBridge.extendProcess X))
      (Switching.FiniteHorizonOccupation.source μ T) :=
  ((CIRTimeBridge.all_horizons_integrable_extendProcess_iff μ X).mpr
    (process_integrable_prod hB hBmeas hBcont F x hF hx hbound)) T hT

/-- The previously constructed finite-menu reward now has L¹ without an
additional state-moment input, conditional on the same unresolved Lyapunov bound. -/
theorem runningReward_integrable {Label : Type*} [Fintype Label]
    [MeasurableSpace Label] [MeasurableSingletonClass Label]
    (level fee : Label → ℝ) (eta : ℝ) (α : ℝ≥0 → Ω → Label)
    (hα : Measurable (Function.uncurry α)) (T : ℝ≥0) :
    Integrable (SwitchingRewardIntegrability.runningReward level fee eta α X T) μ :=
  SwitchingRewardIntegrability.runningReward_integrable level fee eta hα
    (process_measurable hB hBmeas hBcont F x hF hx hbound) T
    (process_integrable_prod hB hBmeas hBcont F x hF hx hbound T)

end ItoPort.CIRUnclippedMoments
