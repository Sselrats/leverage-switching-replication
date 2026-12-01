import ItoPort.CIRNullOccupation
import ItoPort.ActualCIRControl

/-! # Null occupation on the actual supplied-basis CIR state

These statements use the same a.e.-continuous driver repair, supplied
filtration, and canonical state as the actual stochastic-control theorems.
-/

noncomputable section
namespace ItoPort.ActualCIRNullOccupation
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

theorem ae_property (T : ℝ≥0) {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume, p y) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, p ((S).process z.1 z.2) :=
  CIRNullOccupation.ae_property
    (ActualCIRControl.driver_filtered hBF hcont hnull).toIsPreBrownianReal
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    F x hF hx T hp

/-- Actual finite-horizon occupation, without a stationary start assumption. -/
theorem map_prod_absolutelyContinuous (T : ℝ≥0) :
    ((timeMeasure_T T).prod μ).map (Function.uncurry (S).process) ≪ volume := by
  have hX := (CIRPredictable.stronglyMeasurable_uncurry
    (CIRPredictable.state_stronglyPredictable
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous)).measurable
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hzero
  rw [Measure.map_apply hX hN]
  have hp : ∀ᵐ y ∂volume, y ∉ N := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero
  have he := ae_property hBF hcont hnull F x hF hx T hp
  simpa only [ae_iff, not_not, Function.uncurry_def, Set.preimage] using he

/-- For every fixed state-null set there is a single event for all horizons. -/
theorem ae_path_occupation_null_all_horizons {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, timeMeasure_T T {t | (S).process t ω ∈ N} = 0 :=
  CIRNullOccupation.ae_path_occupation_null_all_horizons
    (ActualCIRControl.driver_filtered hBF hcont hnull).toIsPreBrownianReal
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    F x hF hx hN

end ItoPort.ActualCIRNullOccupation
