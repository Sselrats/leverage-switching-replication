import Switching.FiniteHorizonVerification
import MathFin.Foundations.ItoIntegralProcessGeneral

/-!
# Expected payoff with an actual predictable L² Itô integral

This connects the ported Itô integral to the thesis's finite-horizon
verification inequality. Integrability and zero expectation of the noise
are now proved from the external integral construction.

The switched decomposition, drift and jump bounds, and the predictable L²
integrand remain hypotheses. In particular this does not prove a CIR Itô
formula, localization, or admissibility of a CIR switching strategy.
The integrand uses the Brownian natural filtration from the external core.
-/

noncomputable section

namespace ItoPort

open MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessGeneral
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- The finite-horizon payoff bound with its noise realized by the ported
Itô integral; no separate centering or integrability hypothesis is needed. -/
theorem expected_payoff_le_of_ito
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {N : Ω → ℕ} {jump : (ω : Ω) → Fin (N ω) → ℝ}
    {terminal drift running : Ω → ℝ} {initial cost g : ℝ}
    (hterminal : Integrable terminal μ) (hrunning : Integrable running μ)
    (hN : Integrable (fun ω => (N ω : ℝ)) μ)
    (hdecomp : ∀ᵐ ω ∂μ, terminal ω = initial + drift ω + ∑ j, jump ω j +
      itoIntegralCLM_T hB T hBmeas φ ω)
    (hdrift : ∀ᵐ ω ∂μ, drift ω + running ω ≤ g * (T : ℝ))
    (hjump : ∀ᵐ ω ∂μ, ∀ j, jump ω j ≤ cost) :
    (∫ ω, running ω - cost * N ω ∂μ) ≤
      g * (T : ℝ) + initial - ∫ ω, terminal ω ∂μ := by
  exact Switching.FiniteHorizonVerification.expected_payoff_le
    hterminal hrunning hN
    ((Lp.memLp (itoIntegralCLM_T hB T hBmeas φ)).integrable (by norm_num))
    (integral_itoIntegralCLM_T hB T hBmeas φ) hdecomp hdrift hjump

end ItoPort

end
