import MathFin.Foundations.ItoIntegralCLM
import BrownianMotion.StochasticIntegral.Predictable

/-!
# Predictability of CIR-shaped stochastic integrands

The integrand `H * sqrt (2 * X / F)` is predictable when `X` is adapted with
continuous paths and `H` is adapted with left-continuous paths. This is a
measurability result; it does not construct a CIR process or its switching rule.
No positivity assumption is needed here because `Real.sqrt` is defined and
continuous on all of `ℝ`. Positivity matters separately for the CIR interpretation
and the energy estimate.

The finite-horizon bridge identifies the predictable trimmed Lp condition with
the product-measure Lp condition for an actually predictable integrand.
-/

noncomputable section

namespace ItoPort.CIRPredictable

open MeasureTheory Filter Set
open MathFin.ItoIntegralCLM MathFin.ItoIntegralL2
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X H : ℝ≥0 → Ω → ℝ}

/-- The normalized CIR diffusion coefficient multiplied by the bias slope. -/
def diffusionIntegrand (F : ℝ) (H X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  H t ω * Real.sqrt (2 * X t ω / F)

/-- A continuous adapted state process is strongly predictable. -/
theorem state_stronglyPredictable (hX : StronglyAdapted 𝓕 X)
    (hXcont : ∀ ω, Continuous (fun t => X t ω)) : IsStronglyPredictable 𝓕 X :=
  hX.isStronglyPredictable_of_leftContinuous fun ω _ =>
    (hXcont ω).continuousAt.continuousWithinAt

/-- Continuous composition gives the actual CIR coefficient's predictability. -/
theorem sqrtCoefficient_stronglyPredictable (F : ℝ)
    (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (fun t ω => Real.sqrt (2 * X t ω / F)) := by
  have hc : Continuous (fun x : ℝ => Real.sqrt (2 * x / F)) := by fun_prop
  exact hc.comp_stronglyMeasurable hX

/-- Products of predictable processes produce the actual diffusion integrand. -/
theorem diffusionIntegrand_stronglyPredictable_of_predictable (F : ℝ)
    (hH : IsStronglyPredictable 𝓕 H) (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (diffusionIntegrand F H X) := by
  exact hH.mul (sqrtCoefficient_stronglyPredictable F hX)

/-- Predictability is derived from adaptedness and the appropriate path regularity. -/
theorem diffusionIntegrand_stronglyPredictable (F : ℝ)
    (hX : StronglyAdapted 𝓕 X) (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hH : StronglyAdapted 𝓕 H) (hHleft : ∀ ω, IsLeftContinuous (fun t => H t ω)) :
    IsStronglyPredictable 𝓕 (diffusionIntegrand F H X) := by
  exact diffusionIntegrand_stronglyPredictable_of_predictable F
    (hH.isStronglyPredictable_of_leftContinuous hHleft)
    (state_stronglyPredictable hX hXcont)

/-- Predictability also supplies ordinary joint strong measurability. -/
theorem stronglyMeasurable_uncurry (hH : IsStronglyPredictable 𝓕 H) :
    StronglyMeasurable (Function.uncurry H) :=
  hH.mono 𝓕.predictable_le_prod

/-- Stopping at `τ` uses the left-continuous mask `1_{t ≤ τ}`. -/
def stoppingMask (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (t : WithTop ℝ≥0) ≤ τ ω then 1 else 0

/-- The stopping-time property supplies the mask's adaptedness. -/
theorem stoppingMask_stronglyAdapted {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : StronglyAdapted 𝓕 (stoppingMask τ) := by
  intro t
  exact StronglyMeasurable.ite (hτ.measurableSet_ge t)
    stronglyMeasurable_const stronglyMeasurable_const

/-- Inclusion of the stopping endpoint makes the mask left-continuous,
including when the stopping time is infinite. -/
theorem stoppingMask_leftContinuous (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    IsLeftContinuous (fun t => stoppingMask τ t ω) := by
  intro t
  unfold stoppingMask
  by_cases htop : τ ω = ⊤
  · rw [htop]
    simp only [le_top, ite_true]
    exact continuousWithinAt_const
  · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop
    rw [← hr]
    simp only [WithTop.coe_le_coe]
    by_cases htr : t ≤ r
    · apply (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : ℝ≥0 => (1 : ℝ)) (Iio t) t).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simp [le_trans (le_of_lt hs) htr]
      · simp [htr]
    · have hrt : r < t := lt_of_not_ge htr
      apply (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : ℝ≥0 => (0 : ℝ)) (Iio t) t).congr_of_eventuallyEq
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hrt)]
          with s hs
        simp [not_le_of_gt hs]
      · simp [htr]

/-- An actual stopping time yields a predictable stopping mask. -/
theorem stoppingMask_stronglyPredictable {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) : IsStronglyPredictable 𝓕 (stoppingMask τ) :=
  (stoppingMask_stronglyAdapted hτ).isStronglyPredictable_of_leftContinuous
    (stoppingMask_leftContinuous τ)

/-- The actual CIR-shaped integrand remains predictable after stopping. -/
theorem stopped_diffusionIntegrand_stronglyPredictable (F : ℝ)
    (hX : StronglyAdapted 𝓕 X) (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hH : StronglyAdapted 𝓕 H) (hHleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyPredictable 𝓕
      (fun t ω => stoppingMask τ t ω * diffusionIntegrand F H X t ω) :=
  (stoppingMask_stronglyPredictable hτ).mul
    (diffusionIntegrand_stronglyPredictable F hX hXcont hH hHleft)

/-- Evaluating a finite family of continuous slopes at a state and a left-label
process. Left continuity is required of the label used in the integrand. -/
def selectedSlope {n : ℕ} (slope : Fin n → ℝ → ℝ)
    (leftLabel : ℝ≥0 → Ω → Fin n) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  slope (leftLabel t ω) (X t ω)

/-- A finite-label bias slope is predictable from actual label and state
adaptedness and path regularity, rather than a predictability assumption. -/
theorem selectedSlope_stronglyPredictable {n : ℕ} (slope : Fin n → ℝ → ℝ)
    (hslope : ∀ k, Continuous (slope k)) {leftLabel : ℝ≥0 → Ω → Fin n}
    (hlabel : StronglyAdapted 𝓕 leftLabel)
    (hlabelleft : ∀ ω, IsLeftContinuous (fun t => leftLabel t ω))
    (hX : StronglyAdapted 𝓕 X) (hXcont : ∀ ω, Continuous (fun t => X t ω)) :
    IsStronglyPredictable 𝓕 (selectedSlope slope leftLabel X) := by
  have hc : Continuous (fun z : Fin n × ℝ => slope z.1 z.2) :=
    continuous_iff_continuousAt.2 fun z =>
      continuousAt_prod_of_discrete_left.2 (hslope z.1).continuousAt
  exact hc.comp_stronglyMeasurable
    ((hlabel.isStronglyPredictable_of_leftContinuous hlabelleft).prodMk
      (state_stronglyPredictable hX hXcont))

/-- Actual finite-label slope evaluation in the CIR-shaped integrand. -/
theorem finiteLabel_diffusionIntegrand_stronglyPredictable (F : ℝ) {n : ℕ}
    (slope : Fin n → ℝ → ℝ) (hslope : ∀ k, Continuous (slope k))
    {leftLabel : ℝ≥0 → Ω → Fin n} (hlabel : StronglyAdapted 𝓕 leftLabel)
    (hlabelleft : ∀ ω, IsLeftContinuous (fun t => leftLabel t ω))
    (hX : StronglyAdapted 𝓕 X) (hXcont : ∀ ω, Continuous (fun t => X t ω)) :
    IsStronglyPredictable 𝓕
      (diffusionIntegrand F (selectedSlope slope leftLabel X) X) :=
  diffusionIntegrand_stronglyPredictable_of_predictable F
    (selectedSlope_stronglyPredictable slope hslope hlabel hlabelleft hX hXcont)
    (state_stronglyPredictable hX hXcont)

/-- For a nonnegative state, continuity of each slope only on the actual state
space suffices. The proof extends each slope by composing with `max 0`. -/
theorem selectedSlope_stronglyPredictable_nonneg {n : ℕ} (slope : Fin n → ℝ → ℝ)
    (hslope : ∀ k, ContinuousOn (slope k) (Ici 0))
    {leftLabel : ℝ≥0 → Ω → Fin n} (hlabel : StronglyAdapted 𝓕 leftLabel)
    (hlabelleft : ∀ ω, IsLeftContinuous (fun t => leftLabel t ω))
    (hX : StronglyAdapted 𝓕 X) (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hXnonneg : ∀ t ω, 0 ≤ X t ω) :
    IsStronglyPredictable 𝓕 (selectedSlope slope leftLabel X) := by
  have hc : ∀ k, Continuous (fun x : ℝ => slope k (max 0 x)) := fun k =>
    (hslope k).comp_continuous (continuous_const.max continuous_id)
      (fun x => le_max_left 0 x)
  have hp := selectedSlope_stronglyPredictable (fun k x => slope k (max 0 x))
    hc hlabel hlabelleft hX hXcont
  have heq : selectedSlope (fun k x => slope k (max 0 x)) leftLabel X =
      selectedSlope slope leftLabel X := by
    funext t ω
    simp only [selectedSlope, max_eq_right (hXnonneg t ω)]
  rwa [heq] at hp

/-- CIR-shaped finite-label integrands only need slope continuity on `[0,∞)`
when the actual state takes values there. -/
theorem finiteLabel_diffusionIntegrand_stronglyPredictable_nonneg (F : ℝ) {n : ℕ}
    (slope : Fin n → ℝ → ℝ) (hslope : ∀ k, ContinuousOn (slope k) (Ici 0))
    {leftLabel : ℝ≥0 → Ω → Fin n} (hlabel : StronglyAdapted 𝓕 leftLabel)
    (hlabelleft : ∀ ω, IsLeftContinuous (fun t => leftLabel t ω))
    (hX : StronglyAdapted 𝓕 X) (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hXnonneg : ∀ t ω, 0 ≤ X t ω) :
    IsStronglyPredictable 𝓕
      (diffusionIntegrand F (selectedSlope slope leftLabel X) X) :=
  diffusionIntegrand_stronglyPredictable_of_predictable F
    (selectedSlope_stronglyPredictable_nonneg slope hslope hlabel hlabelleft
      hX hXcont hXnonneg)
    (state_stronglyPredictable hX hXcont)

variable {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- For predictable functions, passing to the actual trimmed measure preserves
every Lp seminorm, including the exponent used by the Itô integral. -/
theorem eLpNorm_trimMeasure_T_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsStronglyPredictable (natFiltration hBmeas) Y)
    (p : ℝ≥0∞) :
    eLpNorm (Function.uncurry Y) p (trimMeasure_T (μ := μ) T hBmeas) =
      eLpNorm (Function.uncurry Y) p ((timeMeasure_T T).prod μ) := by
  exact eLpNorm_trim _ hY

/-- The product-measure energy condition is sufficient and necessary for the
actual Itô-domain condition once predictability has been established. -/
theorem memLp_trimMeasure_T_iff (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsStronglyPredictable (natFiltration hBmeas) Y)
    (p : ℝ≥0∞) :
    MemLp (Function.uncurry Y) p (trimMeasure_T (μ := μ) T hBmeas) ↔
      MemLp (Function.uncurry Y) p ((timeMeasure_T T).prod μ) := by
  simp only [memLp_iff, eLpNorm_trimMeasure_T_eq T hBmeas hY p]

/-- Named direction for assembling a predictable L² Itô integrand. -/
theorem memLp_trimMeasure_T_of_predictable (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsStronglyPredictable (natFiltration hBmeas) Y)
    (hY2 : MemLp (Function.uncurry Y) 2 ((timeMeasure_T T).prod μ)) :
    MemLp (Function.uncurry Y) 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  (memLp_trimMeasure_T_iff T hBmeas hY 2).2 hY2

end ItoPort.CIRPredictable

end
