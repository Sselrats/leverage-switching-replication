import ItoPort.CIRMean
import Switching.FiniteHorizonVerification

/-!
# The CIR integral equation removes the long-run bias boundary

These adapters derive the uniform first-moment estimate from an actual
centered Itô decomposition, then use it in the main development's boundary
estimate. The CIR solution, its integrability, and its decomposition remain
explicit inputs. The long-run adapter also retains the finite-horizon
verification inequality; neither an SDE existence theorem nor the full
stochastic switching theorem is asserted here.
-/

noncomputable section

namespace ItoPort.CIRLongRun

open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal
open MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessGeneral

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Linear-growth bias has vanishing expected boundary per unit time;
the required first-moment bound follows from the state equation. -/
theorem expected_boundary_tendsto_zero_of_ito {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {X Y : ℝ → Ω → ℝ} {x K : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K)
    (hslice : ∀ t, 0 ≤ t → Integrable (X t) μ)
    (hprod : ∀ T, 0 ≤ T → Integrable (Function.uncurry X)
      (Switching.FiniteHorizonOccupation.source μ T))
    (φ : (T : ℝ≥0) → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hdecomp : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ,
      X T ω = x + (∫ t in 0..(T : ℝ), (1 - X t ω)) +
        itoIntegralCLM_T hB T hBmeas (φ T) ω)
    (hY : ∀ T, 0 ≤ T → AEStronglyMeasurable (Y T) μ)
    (hb : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ, |Y T ω| ≤ K * (1 + X T ω))
    (initial : ℝ) :
    Tendsto (fun T => (initial - ∫ ω, Y T ω ∂μ) / T) atTop (𝓝 0) := by
  apply Switching.ExpectedBiasBoundary.expected_boundary_tendsto_zero
    hK hslice hY hb (C := 1 + x) _ initial
  intro T hT
  exact CIRMean.mean_le_of_ito hB hBmeas hx hslice hprod φ hdecomp hT

/-- A finite-horizon verification inequality and the actual normalized
state equation imply the paper's expected long-run upper bound. -/
theorem liminf_average_le_of_ito {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {X Y : ℝ → Ω → ℝ} {J : ℝ → ℝ} {x K g initial : ℝ}
    (hx : 0 ≤ x) (hK : 0 ≤ K)
    (hslice : ∀ t, 0 ≤ t → Integrable (X t) μ)
    (hprod : ∀ T, 0 ≤ T → Integrable (Function.uncurry X)
      (Switching.FiniteHorizonOccupation.source μ T))
    (φ : (T : ℝ≥0) → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hdecomp : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ,
      X T ω = x + (∫ t in 0..(T : ℝ), (1 - X t ω)) +
        itoIntegralCLM_T hB T hBmeas (φ T) ω)
    (hY : ∀ T, 0 ≤ T → AEStronglyMeasurable (Y T) μ)
    (hb : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ, |Y T ω| ≤ K * (1 + X T ω))
    (hfinite : ∀ T, 0 < T → J T ≤ g * T + initial - ∫ ω, Y T ω ∂μ) :
    liminf (fun T => ((J T / T : ℝ) : EReal)) atTop ≤ (g : EReal) := by
  apply Switching.FiniteHorizonVerification.liminf_average_le_of_moment_bound
    hK hslice hY hb (C := 1 + x) _ hfinite
  intro T hT
  exact CIRMean.mean_le_of_ito hB hBmeas hx hslice hprod φ hdecomp hT

end ItoPort.CIRLongRun
