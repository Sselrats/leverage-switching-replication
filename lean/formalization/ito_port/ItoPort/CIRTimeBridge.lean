import MathFin.Foundations.ItoIntegralCLM
import Switching.FiniteHorizonOccupation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Real and nonnegative-real finite-horizon time measures

The imported Itô integral uses Lebesgue time on `ℝ≥0`, defined as the comap
of real Lebesgue measure along the coercion. The occupation and mean modules
use real Lebesgue measure restricted to `(0,T]`. The coercion pushes the first
restricted measure, and its product with the sample measure, to the second.

Consequently integrability, Lp membership, a.e. properties, and integrals agree
under restriction of a real-time process. Conversely `extendProcess` extends
an NNReal-time process by its value at zero on negative times; it has exactly
the same positive-horizon data. No moment estimate or SDE identity is assumed.
-/

noncomputable section

namespace ItoPort.CIRTimeBridge

open MeasureTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

theorem coe_image_Ioc (T : ℝ≥0) :
    ((↑) : ℝ≥0 → ℝ) '' Ioc 0 T = Ioc (0 : ℝ) T := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  · intro hx
    exact ⟨⟨x, hx.1.le⟩, ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩, rfl⟩

/-- The actual nonnegative-real time measure pushes forward to restricted real Lebesgue measure. -/
theorem map_timeMeasure_T (T : ℝ≥0) :
    (timeMeasure_T T).map ((↑) : ℝ≥0 → ℝ) =
      Switching.FiniteHorizonOccupation.timeMeasure T := by
  rw [timeMeasure_T, MathFin.ItoIntegralL2.timeMeasure,
    measurableEmbedding_nnrealCoe.restrict_comap,
    measurableEmbedding_nnrealCoe.map_comap, coe_image_Ioc]
  rw [Measure.restrict_restrict measurableEmbedding_nnrealCoe.measurableSet_range]
  congr 1
  apply inter_eq_self_of_subset_right
  intro x hx
  exact ⟨⟨x, hx.1.le⟩, rfl⟩

/-- Coercion changes only the time coordinate of a time/sample pair. -/
def timeSampleCoe (z : ℝ≥0 × Ω) : ℝ × Ω := ((z.1 : ℝ), z.2)

theorem timeSampleCoe_measurableEmbedding : MeasurableEmbedding (timeSampleCoe (Ω := Ω)) :=
  measurableEmbedding_nnrealCoe.prodMap MeasurableEmbedding.id

/-- Equality of the actual product measures used by the two formalizations. -/
theorem map_source (μ : Measure Ω) [SFinite μ] (T : ℝ≥0) :
    ((timeMeasure_T T).prod μ).map timeSampleCoe =
      Switching.FiniteHorizonOccupation.source μ T := by
  change ((timeMeasure_T T).prod μ).map (Prod.map ((↑) : ℝ≥0 → ℝ) id) = _
  rw [← Measure.map_prod_map _ _ measurableEmbedding_nnrealCoe.measurable measurable_id,
    Measure.map_id, map_timeMeasure_T]
  rfl

/-- Even nonmeasurable predicates transfer, because the coercion is a measurable embedding. -/
theorem ae_time_iff (T : ℝ≥0) {p : ℝ → Prop} :
    (∀ᵐ t ∂Switching.FiniteHorizonOccupation.timeMeasure T, p t) ↔
      ∀ᵐ t : ℝ≥0 ∂timeMeasure_T T, p (t : ℝ) := by
  rw [← map_timeMeasure_T]
  exact measurableEmbedding_nnrealCoe.ae_map_iff

theorem ae_source_iff (μ : Measure Ω) [SFinite μ] (T : ℝ≥0) {p : ℝ × Ω → Prop} :
    (∀ᵐ z ∂Switching.FiniteHorizonOccupation.source μ T, p z) ↔
      ∀ᵐ z ∂(timeMeasure_T T).prod μ, p (timeSampleCoe z) := by
  rw [← map_source]
  exact timeSampleCoe_measurableEmbedding.ae_map_iff

theorem integrable_time_iff (T : ℝ≥0) (f : ℝ → ℝ) :
    Integrable f (Switching.FiniteHorizonOccupation.timeMeasure T) ↔
      Integrable (fun t : ℝ≥0 => f t) (timeMeasure_T T) := by
  rw [← map_timeMeasure_T]
  exact measurableEmbedding_nnrealCoe.integrable_map_iff

theorem integrable_source_iff (μ : Measure Ω) [SFinite μ] (T : ℝ≥0) (f : ℝ × Ω → ℝ) :
    Integrable f (Switching.FiniteHorizonOccupation.source μ T) ↔
      Integrable (fun z => f (timeSampleCoe z)) ((timeMeasure_T T).prod μ) := by
  rw [← map_source]
  exact timeSampleCoe_measurableEmbedding.integrable_map_iff

/-- Integral equality holds for the totalized Bochner integral as well;
the separate integrability equivalences identify when it represents an L¹ integral. -/
theorem integral_time_eq (T : ℝ≥0) (f : ℝ → ℝ) :
    (∫ t, f t ∂Switching.FiniteHorizonOccupation.timeMeasure T) =
      ∫ t : ℝ≥0, f t ∂timeMeasure_T T := by
  rw [← map_timeMeasure_T]
  exact measurableEmbedding_nnrealCoe.integral_map f

/-- The interval-integral notation used in the real-time mean equation matches
the actual finite-time measure used by the Itô integral. -/
theorem intervalIntegral_eq (T : ℝ≥0) (f : ℝ → ℝ) :
    (∫ t in 0..(T : ℝ), f t) = ∫ t : ℝ≥0, f t ∂timeMeasure_T T := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  exact integral_time_eq T f

theorem integral_source_eq (μ : Measure Ω) [SFinite μ] (T : ℝ≥0) (f : ℝ × Ω → ℝ) :
    (∫ z, f z ∂Switching.FiniteHorizonOccupation.source μ T) =
      ∫ z, f (timeSampleCoe z) ∂(timeMeasure_T T).prod μ := by
  rw [← map_source]
  exact timeSampleCoe_measurableEmbedding.integral_map f

theorem lintegral_time_eq (T : ℝ≥0) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t, f t ∂Switching.FiniteHorizonOccupation.timeMeasure T) =
      ∫⁻ t : ℝ≥0, f t ∂timeMeasure_T T := by
  rw [← map_timeMeasure_T]
  exact measurableEmbedding_nnrealCoe.lintegral_map f

theorem lintegral_source_eq (μ : Measure Ω) [SFinite μ] (T : ℝ≥0) (f : ℝ × Ω → ℝ≥0∞) :
    (∫⁻ z, f z ∂Switching.FiniteHorizonOccupation.source μ T) =
      ∫⁻ z, f (timeSampleCoe z) ∂(timeMeasure_T T).prod μ := by
  rw [← map_source]
  exact timeSampleCoe_measurableEmbedding.lintegral_map f

theorem eLpNorm_source_eq (μ : Measure Ω) [SFinite μ] (T : ℝ≥0)
    (f : ℝ × Ω → ℝ) (p : ℝ≥0∞) :
    eLpNorm f p (Switching.FiniteHorizonOccupation.source μ T) =
      eLpNorm (fun z => f (timeSampleCoe z)) p ((timeMeasure_T T).prod μ) := by
  rw [← map_source]
  exact timeSampleCoe_measurableEmbedding.eLpNorm_map_measure

theorem memLp_source_iff (μ : Measure Ω) [SFinite μ] (T : ℝ≥0)
    (f : ℝ × Ω → ℝ) (p : ℝ≥0∞) :
    MemLp f p (Switching.FiniteHorizonOccupation.source μ T) ↔
      MemLp (fun z => f (timeSampleCoe z)) p ((timeMeasure_T T).prod μ) := by
  rw [← map_source]
  exact timeSampleCoe_measurableEmbedding.memLp_map_measure_iff

/-- Restriction of a real-time process to nonnegative time. -/
def restrictProcess (X : ℝ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := X t ω

/-- Extend by the time-zero value for negative time, which none of the source measures charge. -/
def extendProcess (X : ℝ≥0 → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := X t.toNNReal ω

omit [MeasurableSpace Ω] in
@[simp] theorem extendProcess_coe (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    extendProcess X t ω = X t ω := by
  simp only [extendProcess, Real.toNNReal_coe]

theorem integrable_restrictProcess_iff (μ : Measure Ω) [SFinite μ] (T : ℝ≥0)
    (X : ℝ → Ω → ℝ) :
    Integrable (Function.uncurry X) (Switching.FiniteHorizonOccupation.source μ T) ↔
      Integrable (Function.uncurry (restrictProcess X)) ((timeMeasure_T T).prod μ) :=
  integrable_source_iff μ T (Function.uncurry X)

/-- Directly supplies the real-time `hprod` of `CIRMean` from the NNReal-time state condition. -/
theorem integrable_extendProcess_iff (μ : Measure Ω) [SFinite μ] (T : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) :
    Integrable (Function.uncurry (extendProcess X))
        (Switching.FiniteHorizonOccupation.source μ T) ↔
      Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ) := by
  simpa +unfoldPartialApp only [timeSampleCoe, Function.uncurry, extendProcess,
    Real.toNNReal_coe] using
    integrable_source_iff μ T (Function.uncurry (extendProcess X))

theorem integral_extendProcess_eq (μ : Measure Ω) [SFinite μ] (T : ℝ≥0)
    (X : ℝ≥0 → Ω → ℝ) :
    (∫ z, extendProcess X z.1 z.2 ∂Switching.FiniteHorizonOccupation.source μ T) =
      ∫ z, X z.1 z.2 ∂(timeMeasure_T T).prod μ := by
  simpa +unfoldPartialApp only [timeSampleCoe, Function.uncurry, extendProcess,
    Real.toNNReal_coe] using
    integral_source_eq μ T (Function.uncurry (extendProcess X))

omit [MeasurableSpace Ω] in
/-- In particular, the actual state integral in the drift equation is unchanged by extension. -/
theorem intervalIntegral_extendProcess_eq (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (∫ t in 0..(T : ℝ), extendProcess X t ω) =
      ∫ t, X t ω ∂timeMeasure_T T := by
  simpa only [extendProcess_coe] using intervalIntegral_eq T (fun t => extendProcess X t ω)

omit [MeasurableSpace Ω] in
/-- Direct bridge for the normalized CIR drift in the two integral-equation conventions. -/
theorem drift_intervalIntegral_extendProcess_eq (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (∫ t in 0..(T : ℝ), (1 - extendProcess X t ω)) =
      ∫ t, (1 - X t ω) ∂timeMeasure_T T := by
  simpa only [extendProcess_coe] using intervalIntegral_eq T (fun t => 1 - extendProcess X t ω)

/-- The product integrability hypotheses match for every nonnegative real horizon. -/
theorem all_horizons_integrable_extendProcess_iff (μ : Measure Ω) [SFinite μ]
    (X : ℝ≥0 → Ω → ℝ) :
    (∀ T : ℝ, 0 ≤ T → Integrable (Function.uncurry (extendProcess X))
      (Switching.FiniteHorizonOccupation.source μ T)) ↔
      ∀ T : ℝ≥0, Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ) := by
  constructor
  · intro h T
    exact (integrable_extendProcess_iff μ T X).mp (h T T.coe_nonneg)
  · intro h T hT
    exact (integrable_extendProcess_iff μ ⟨T, hT⟩ X).mpr (h ⟨T, hT⟩)

/-- Time-slice integrability also agrees, independently of the product-measure result. -/
theorem all_slices_integrable_extendProcess_iff (μ : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) :
    (∀ t : ℝ, 0 ≤ t → Integrable (extendProcess X t) μ) ↔
      ∀ t : ℝ≥0, Integrable (X t) μ := by
  constructor
  · intro h t
    simpa +unfoldPartialApp only [extendProcess, Real.toNNReal_coe] using h t t.coe_nonneg
  · intro h t _
    exact h t.toNNReal

end ItoPort.CIRTimeBridge

end
