import ItoPort.FiniteSolutionFixedPoint

/-!
# Pathwise uniqueness of actual finite solutions in the contraction regime

The equation and genuine moments of each solution identify its raw state as a
Picard fixed point. Equality of those fixed points identifies their diffusion
classes and their common-event continuous representations. No desired state
equality or noise-energy estimate is an input. Frozen paths also agree after T.
-/

noncomputable section

namespace ItoPort.ShortHorizonUniqueness

open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralCLM MathFin.SDEExistence
open FiniteHorizonSolution FiniteSolutionFixedPoint
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x₀ : ℝ}

theorem rawState_eq (S R : Solution (μ := μ) T hBmeas b σ x₀)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1) :
    rawState S = rawState R := by
  obtain ⟨Z, _, huniq⟩ := picardMap_exists_unique_fixedPoint hB T hBmeas hBcont hb hσ
    (Lp.const 2 (trimMeasure_T (μ := μ) T hBmeas) x₀) hc
  exact (huniq (rawState S) (rawState_fixed S hB hBcont hb hσ)).trans
    (huniq (rawState R) (rawState_fixed R hB hBcont hb hσ)).symm

theorem diffusion_eq (S R : Solution (μ := μ) T hBmeas b σ x₀)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1) :
    S.diffusion = R.diffusion := by
  rw [diffusion_eq_lipComp S hσ, diffusion_eq_lipComp R hσ, rawState_eq S R hB hBcont hb hσ hc]

/-- A single event carries equality at every time, including the frozen tail. -/
theorem indistinguishable (S R : Solution (μ := μ) T hBmeas b σ x₀)
    (hB : IsPreBrownianReal B μ) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, S.process t ω = R.process t ω := by
  have hr := rawState_eq S R hB hBcont hb hσ hc
  filter_upwards [process_eq_raw_components S hb hσ, process_eq_raw_components R hb hσ]
    with ω hS hR t
  have heq (s : ℝ≥0) (hs : s ≤ T) : S.process s ω = R.process s ω := by
    rw [hS s hs, hR s hs, hr]
  by_cases ht : t ≤ T
  · exact heq t ht
  · rw [S.frozen t (le_of_not_ge ht) ω, R.frozen t (le_of_not_ge ht) ω]
    exact heq T le_rfl

end ItoPort.ShortHorizonUniqueness
