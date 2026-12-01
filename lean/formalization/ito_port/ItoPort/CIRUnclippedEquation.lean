import ItoPort.CIRUnclippedMoments
import ItoPort.AugmentedStoppedIto
import ItoPort.ContinuousItoAlgebra

/-!
# Conditional actual SDE of the patched positive CIR path

The unresolved stopped Lyapunov expectation bound remains an explicit input.
Conditional on it, the previously constructed path has finite product first
moments. These prove finite-horizon L² membership of its actual square-root
coefficient, which is inserted into the existing raw predictable Itô operator.
Stopping this raw class at each actual clipped exit gives precisely the stopped
class of that actual clipped solution. No SDE identity or infinite-time L²
condition is assumed.
-/

noncomputable section
namespace ItoPort.CIRUnclippedEquation

open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalization CIRExitTimes CIRLocalCoefficients
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  (hbound : CIRUnclippedPath.StoppedLyapunovBound hB hBmeas hBcont F x hF hx)

local notation "S" => CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx
local notation "τ" => CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx
local notation "hτ" => CIRGlobalClippingFamily.exit_isStoppingTime hB hBmeas hBcont F x hF hx

include hbound

/-- Predictability of the literal, unclipped square-root coefficient. -/
theorem coefficient_predictable :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
      (fun t ω => diffusion F (X t ω)) :=
  CIRPredictable.sqrtCoefficient_stronglyPredictable F
    (CIRUnclippedMoments.process_stronglyPredictable hB hBmeas hBcont F x hF hx hbound)

/-- Actual finite-horizon L² membership is derived from proved product L¹ moments. -/
theorem coefficient_memLp (T : ℝ≥0) :
    MemLp (fun z : ℝ≥0 × Ω => diffusion F (X z.1 z.2)) 2
      ((timeMeasure_T T).prod μ) := by
  have hm := CIRIntegrandL2.memLp_integrand (F := F) (K := 1)
    (H := fun _ : ℝ≥0 × Ω => (1 : ℝ)) («X» := Function.uncurry X)
    (lt_trans zero_lt_one hF) (by norm_num)
    (CIRUnclippedMoments.process_integrable_prod hB hBmeas hBcont F x hF hx hbound T)
    aestronglyMeasurable_const
    (ae_of_all _ (fun z =>
      (CIRUnclippedPath.process_positive hB hBmeas hBcont F x hF hx z.1 z.2).le))
    (ae_of_all _ (fun _ => by norm_num))
  change MemLp (fun z : ℝ≥0 × Ω => 1 * diffusion F (X z.1 z.2)) 2
    ((timeMeasure_T T).prod μ) at hm
  simpa only [one_mul] using hm

/-- The genuine finite-horizon raw L² coefficient of the patched process. -/
def diffusionClass (T : ℝ≥0) : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas
    (coefficient_predictable hB hBmeas hBcont F x hF hx hbound)
    (coefficient_memLp hB hBmeas hBcont F x hF hx hbound T)

theorem diffusionClass_coe (T : ℝ≥0) :
    ⇑(diffusionClass hB hBmeas hBcont F x hF hx hbound T)
      =ᵐ[(timeMeasure_T T).prod μ] fun z => diffusion F (X z.1 z.2) :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas
    (coefficient_predictable hB hBmeas hBcont F x hF hx hbound)
    (coefficient_memLp hB hBmeas hBcont F x hF hx hbound T)

omit hbound in
private theorem clipped_state_mem (n : ℕ) (ω : Ω) {s : ℝ≥0}
    (hs : (s : WithTop ℝ≥0) ≤ τ n ω) :
    (S n).process s ω ∈ Icc (lower x n) (upper x n) := by
  have hi := CIRGlobalClippingFamily.initial_mem hB hBmeas hBcont F x hF hx n ω
  exact state_mem_Icc_until_exit (S n).continuous ⟨hi.1.le, hi.2.le⟩ hs

/-- The actual raw classes agree after stopping, not just their totalized integrals. -/
theorem stopped_diffusionClass_eq (T t : ℝ≥0) (n : ℕ) :
    augStopLp T hBmeas (StoppingApproximation.cap t (τ n))
        (StoppingApproximation.cap_isStoppingTime _ t (hτ n))
        (diffusionClass hB hBmeas hBcont F x hF hx hbound T) =
      augStopLp T hBmeas (StoppingApproximation.cap t (τ n))
        (StoppingApproximation.cap_isStoppingTime _ t (hτ n)) ((S n).diffusion T) := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  filter_upwards [coeFn_augStopLp T hBmeas (StoppingApproximation.cap t (τ n))
      (StoppingApproximation.cap_isStoppingTime _ t (hτ n))
      (diffusionClass hB hBmeas hBcont F x hF hx hbound T),
    coeFn_augStopLp T hBmeas (StoppingApproximation.cap t (τ n))
      (StoppingApproximation.cap_isStoppingTime _ t (hτ n)) ((S n).diffusion T),
    diffusionClass_coe hB hBmeas hBcont F x hF hx hbound T, (S n).coefficient T,
    Measure.quasiMeasurePreserving_snd.ae
      (CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hbound)]
    with z hl hr hφ hψ hagree
  rw [hl, hr, hφ, hψ, StoppedIntegrandLimit.mask_eq_if]
  by_cases hs : z.1 ≤ StoppingApproximation.cap t (τ n) z.2
  · have he : (z.1 : WithTop ℝ≥0) ≤ τ n z.2 := by
      have hc := WithTop.coe_le_coe.mpr hs
      rw [StoppingApproximation.coe_cap] at hc
      exact hc.trans (min_le_left _ _)
    rw [ite_eq_left hs, one_mul, one_mul, hagree n z.1 he,
      clippedDiffusion_eq (clipped_state_mem hB hBmeas hBcont F x hF hx n z.2 he)]
  · simp only [ite_eq_right hs, zero_mul]

/-- Actual stopped Itô outputs agree at the capped random time. -/
theorem stopped_noise_eq (T t : ℝ≥0) (ht : t ≤ T) (n : ℕ) :
    (fun ω => itoContinuousMod T hBmeas
      (diffusionClass hB hBmeas hBcont F x hF hx hbound T)
      (StoppingApproximation.cap t (τ n) ω) ω) =ᵐ[μ]
    fun ω => itoContinuousMod T hBmeas ((S n).diffusion T)
      (StoppingApproximation.cap t (τ n) ω) ω := by
  have hl := AugmentedStoppedIto.integral_augStopLp hB T hBmeas hBcont
    (StoppingApproximation.cap_isStoppingTime _ t (hτ n))
    (fun ω => (StoppingApproximation.cap_le t (τ n) ω).trans ht)
    (diffusionClass hB hBmeas hBcont F x hF hx hbound T)
  have hr := AugmentedStoppedIto.integral_augStopLp hB T hBmeas hBcont
    (StoppingApproximation.cap_isStoppingTime _ t (hτ n))
    (fun ω => (StoppingApproximation.cap_le t (τ n) ω).trans ht) ((S n).diffusion T)
  rw [stopped_diffusionClass_eq hB hBmeas hBcont F x hF hx hbound T t n] at hl
  exact hl.symm.trans hr

/-- Stopping the constructed path gives the actual unclipped drift and noise
at the capped time. The identity is derived from the clipped solution equation. -/
theorem equation_at_cap (T t : ℝ≥0) (ht : t ≤ T) (n : ℕ) :
    ∀ᵐ ω ∂μ, X (StoppingApproximation.cap t (τ n) ω) ω = x +
      (∫ s, drift (X s ω) ∂timeMeasure_T (StoppingApproximation.cap t (τ n) ω)) +
      itoContinuousMod T hBmeas
        (diffusionClass hB hBmeas hBcont F x hF hx hbound T)
        (StoppingApproximation.cap t (τ n) ω) ω := by
  filter_upwards [(S n).equation T,
    stopped_noise_eq hB hBmeas hBcont F x hF hx hbound T t ht n,
    CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hbound]
    with ω heq hnoise hagree
  have hcτ : ((StoppingApproximation.cap t (τ n) ω : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω := by
    rw [StoppingApproximation.coe_cap]
    exact min_le_left _ _
  have hd : (∫ s, clippedDrift (lower x n) (upper x n) ((S n).process s ω)
      ∂timeMeasure_T (StoppingApproximation.cap t (τ n) ω)) =
      ∫ s, drift (X s ω) ∂timeMeasure_T (StoppingApproximation.cap t (τ n) ω) := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ s ∂timeMeasure_T (StoppingApproximation.cap t (τ n) ω),
      s ∈ Ioc (0 : ℝ≥0) (StoppingApproximation.cap t (τ n) ω) from
      ae_restrict_mem measurableSet_Ioc] with s hs
    have hsτ : (s : WithTop ℝ≥0) ≤ τ n ω :=
      (WithTop.coe_le_coe.mpr hs.2).trans hcτ
    rw [hagree n s hsτ,
      clippedDrift_eq (clipped_state_mem hB hBmeas hBcont F x hF hx n ω hsτ)]
  rw [hagree n _ hcτ, heq _ ((StoppingApproximation.cap_le t (τ n) ω).trans ht),
    hd, ← hnoise]

/-- Unbounded actual exits remove stopping at each fixed time. -/
theorem equation_at (T t : ℝ≥0) (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, X t ω = x + (∫ s, drift (X s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas
        (diffusionClass hB hBmeas hBcont F x hF hx hbound T) t ω := by
  have hcaps : ∀ᵐ ω ∂μ, ∀ n : ℕ, X (StoppingApproximation.cap t (τ n) ω) ω = x +
      (∫ s, drift (X s ω) ∂timeMeasure_T (StoppingApproximation.cap t (τ n) ω)) +
      itoContinuousMod T hBmeas
        (diffusionClass hB hBmeas hBcont F x hF hx hbound T)
        (StoppingApproximation.cap t (τ n) ω) ω :=
    ae_all_iff.mpr (fun n => equation_at_cap hB hBmeas hBcont F x hF hx hbound T t ht n)
  filter_upwards [hcaps,
    CIRUnclippedPath.exits_unbounded_ae hB hBmeas hBcont F x hF hx hbound]
    with ω hc he
  obtain ⟨n, hn⟩ := he t
  have hcap : StoppingApproximation.cap t (τ n) ω = t := by
    apply WithTop.coe_injective
    rw [StoppingApproximation.coe_cap, min_eq_right hn.le]
  simpa only [hcap] using hc n

omit hbound in
/-- The literal drift primitive is continuous on every path. -/
theorem driftPrimitive_continuous (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ s, drift (X s ω) ∂timeMeasure_T t) := by
  have hf : Continuous (fun s : ℝ => drift (X s.toNNReal ω)) :=
    drift_lipschitz.continuous.comp
      ((CIRUnclippedPath.process_continuous hB hBmeas hBcont F x hF hx ω).comp
        (by fun_prop))
  have hi : Continuous (fun t : ℝ => ∫ s in 0..t, drift (X s.toNNReal ω)) :=
    continuous_iff_continuousAt.mpr (fun t => (hf.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)
  have hc := hi.comp NNReal.continuous_coe
  convert hc using 1
  funext t
  change (∫ s, drift (X s ω) ∂timeMeasure_T t) =
    ∫ s in 0..(t : ℝ), drift (X s.toNNReal ω)
  simpa only [Real.toNNReal_coe] using
    (CIRTimeBridge.intervalIntegral_eq t (fun s => drift (X s.toNNReal ω))).symm

/-- One probability-one event carries the actual unclipped SDE at every time
of a fixed finite horizon. The stopped Lyapunov bound is still an explicit input. -/
theorem equation (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      X t ω = x + (∫ s, drift (X s ω) ∂timeMeasure_T t) +
        itoContinuousMod T hBmeas
          (diffusionClass hB hBmeas hBcont F x hF hx hbound T) t ω := by
  have hl : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => X t ω) :=
    ae_of_all _ (fun ω =>
      (CIRUnclippedPath.process_continuous hB hBmeas hBcont F x hF hx ω).comp
        continuous_subtype_val)
  have hr : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      x + (∫ s, drift (X s ω) ∂timeMeasure_T t) + itoContinuousMod T hBmeas
        (diffusionClass hB hBmeas hBcont F x hF hx hbound T) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont
      (diffusionClass hB hBmeas hBcont F x hF hx hbound T)] with ω hm
    exact (continuous_const.add
      ((driftPrimitive_continuous hB hBmeas hBcont F x hF hx ω).comp
        continuous_subtype_val)).add
      (hm.comp_continuous continuous_subtype_val (fun t => t.property))
  have he := indistinguishable_of_modification hl hr
    (fun t : Icc (0 : ℝ≥0) T =>
      equation_at hB hBmeas hBcont F x hF hx hbound T t t.property.2)
  filter_upwards [he] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩

/-- A countable intersection gives simultaneous equations for every integer
horizon, with every time on each such horizon included. -/
theorem equation_integer_horizons :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ t : ℝ≥0, t ≤ m →
      X t ω = x + (∫ s, drift (X s ω) ∂timeMeasure_T t) +
        itoContinuousMod m hBmeas
          (diffusionClass hB hBmeas hBcont F x hF hx hbound m) t ω :=
  ae_all_iff.mpr (fun m => equation hB hBmeas hBcont F x hF hx hbound m)

/-- An all-time noise process chosen from actual finite-horizon Itô processes.
Its definition never calls an infinite-horizon L² operator. -/
def noise (t : ℝ≥0) (ω : Ω) : ℝ :=
  itoContinuousMod (AllTimePathGluing.horizonIndex t) hBmeas
    (diffusionClass hB hBmeas hBcont F x hF hx hbound
      (AllTimePathGluing.horizonIndex t)) t ω

/-- On one event, the actual path satisfies its SDE for all nonnegative times. -/
theorem equation_allTimes :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
      X t ω = x + (∫ s, drift (X s ω) ∂timeMeasure_T t) +
        noise hB hBmeas hBcont F x hF hx hbound t ω := by
  filter_upwards [equation_integer_horizons hB hBmeas hBcont F x hF hx hbound]
    with ω hω t
  exact hω (AllTimePathGluing.horizonIndex t) t
    (AllTimePathGluing.lt_horizonIndex t).le

/-- Every finite prefix of the all-time noise is the actual continuous Itô
representative of the literal diffusion class on that prefix. -/
theorem noise_eq_on_horizon (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      noise hB hBmeas hBcont F x hF hx hbound t ω =
        itoContinuousMod T hBmeas
          (diffusionClass hB hBmeas hBcont F x hF hx hbound T) t ω := by
  filter_upwards [equation_allTimes hB hBmeas hBcont F x hF hx hbound,
    equation hB hBmeas hBcont F x hF hx hbound T] with ω hall hT t ht
  exact add_left_cancel ((hall t).symm.trans (hT t ht))

/-- The global noise has continuous paths on a probability-one event. -/
theorem noise_continuous_ae :
    ∀ᵐ ω ∂μ, Continuous (fun t => noise hB hBmeas hBcont F x hF hx hbound t ω) := by
  filter_upwards [equation_allTimes hB hBmeas hBcont F x hF hx hbound] with ω hω
  have he : (fun t => noise hB hBmeas hBcont F x hF hx hbound t ω) =
      fun t => X t ω - (x + ∫ s, drift (X s ω) ∂timeMeasure_T t) := by
    funext t
    exact eq_sub_of_add_eq' (hω t).symm
  rw [he]
  exact (CIRUnclippedPath.process_continuous hB hBmeas hBcont F x hF hx ω).sub
    (continuous_const.add (driftPrimitive_continuous hB hBmeas hBcont F x hF hx ω))

end ItoPort.CIRUnclippedEquation
