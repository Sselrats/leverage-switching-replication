import ItoPort.CIRPredictable
import ItoPort.CIRIntegrandL2

/-!
# A forcing path that retains the past in the original filtration

Clamping a continuous adapted path at a deterministic time preserves adaptation
to the original absolute-time filtration and produces a predictable process.
Uniform, genuine second moments on the old interval give product L² membership
on every finite new horizon. No independence from a restarted Brownian motion
or new initial sigma-algebra is presumed.
-/

noncomputable section

namespace ItoPort.PastForcing

open MeasureTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {X : ℝ≥0 → Ω → ℝ}

def frozenPast (a : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := X (min t a) ω

theorem frozenPast_eq_before (a : ℝ≥0) {t : ℝ≥0} (ht : t ≤ a) (ω : Ω) :
    frozenPast a X t ω = X t ω := by simp only [frozenPast, min_eq_left ht]

theorem frozenPast_eq_after (a : ℝ≥0) {t : ℝ≥0} (ht : a ≤ t) (ω : Ω) :
    frozenPast a X t ω = X a ω := by simp only [frozenPast, min_eq_right ht]

theorem frozenPast_continuous (a : ℝ≥0) (hcont : ∀ ω, Continuous (fun t => X t ω)) (ω : Ω) :
    Continuous (fun t => frozenPast a X t ω) :=
  (hcont ω).comp (continuous_id.min continuous_const)

theorem frozenPast_stronglyAdapted (a : ℝ≥0) (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (frozenPast a X) :=
  fun t => hX.stronglyMeasurable_le (min_le_left t a)

theorem frozenPast_stronglyPredictable (a : ℝ≥0) (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) : IsStronglyPredictable 𝓕 (frozenPast a X) :=
  (frozenPast_stronglyAdapted a hX).isStronglyPredictable_of_leftContinuous
    (fun ω _ => (frozenPast_continuous a hcont ω).continuousAt.continuousWithinAt)

/-- Uniform second moments include slice integrability; a bound on a totalized
real integral alone would not justify the product L² conclusion. -/
theorem frozenPast_memLp {μ : Measure Ω} [SFinite μ] (T a : ℝ≥0)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) {C : ℝ}
    (hslice : ∀ s : ℝ≥0, s ≤ a → MemLp (X s) 2 μ)
    (hbound : ∀ s : ℝ≥0, s ≤ a → (∫ ω, (X s ω) ^ 2 ∂μ) ≤ C) :
    MemLp (Function.uncurry (frozenPast a X)) 2 ((timeMeasure_T T).prod μ) := by
  have hm : StronglyMeasurable (Function.uncurry (frozenPast a X)) :=
    (frozenPast_stronglyPredictable a hX hcont).mono 𝓕.predictable_le_prod
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  apply CIRIntegrandL2.integrable_prod_of_integral_bound (hm.pow 2).measurable
    (Eventually.of_forall fun z => sq_nonneg _)
  · exact Eventually.of_forall fun t => (hslice (min t a) (min_le_right t a)).integrable_sq
  · exact Eventually.of_forall fun t => hbound (min t a) (min_le_right t a)

end ItoPort.PastForcing
