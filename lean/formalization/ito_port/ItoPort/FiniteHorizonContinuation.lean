import ItoPort.FiniteHorizonSolution
import ItoPort.RepairedTailSolution
import ItoPort.HorizonCoefficientGluing
import ItoPort.HorizonNoiseGluing
import ItoPort.FiniteSubdivision

/-!
# Actual Lipschitz SDE solutions on arbitrary finite horizons

The old continuous adapted solution supplies the forcing and its genuine
slice moments supply product L² on the next horizon. A constructed tail
fixed point is repaired within the same augmented filtration. Zero extension
and addition identify its full diffusion integrand and its common-event SDE.
Finite subdivision then constructs a solution on any prescribed finite horizon.

The CIR specialization uses globally clipped coefficients. It does not remove
the clipping or prove compatibility between different clipping levels.
-/

noncomputable section

namespace ItoPort.FiniteHorizonContinuation

open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal
open FiniteHorizonSolution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (x₀ : ℝ)

/-- Construct the next finite-horizon solution from the actual old solution. -/
def extend (a T : ℝ≥0) (haT : a ≤ T)
    (S : Solution (μ := μ) a hBmeas b σ x₀)
    (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1) :
    Solution (μ := μ) T hBmeas b σ x₀ := by
  let hs := fun (t : ℝ≥0) (_ : t ≤ a) => (S.moments t).1
  let hm := fun (t : ℝ≥0) (_ : t ≤ a) => (S.moments t).2
  let U := RepairedTailSolution.process hB T a haT hBmeas hBcont hb hσ x₀
    S.process S.continuous S.adapted hs hm hc
  let ψ := RepairedTailSolution.diffusionClass hB T a haT hBmeas hBcont hb hσ
    S.process S.continuous S.adapted hs hm hc
  have heq := RepairedTailSolution.process_eq_old_before hB T a haT hBmeas hBcont hb hσ x₀
    S.process S.continuous S.adapted hs hm hc
  refine {
    process := U
    diffusion := HorizonNoiseGluing.combined a T haT hBmeas S.diffusion ψ
    momentBound := RepairedTailSolution.secondMomentBound hB T a haT hBmeas hBcont hb hσ
      S.process S.continuous S.adapted hs hm hc
    continuous := RepairedTailSolution.process_continuous hB T a haT hBmeas hBcont hb hσ x₀
      S.process S.continuous S.adapted hs hm hc
    adapted := RepairedTailSolution.process_stronglyAdapted hB T a haT hBmeas hBcont hb hσ x₀
      S.process S.continuous S.adapted hs hm hc
    initial := RepairedTailSolution.process_zero hB T a haT hBmeas hBcont hb hσ x₀
      S.process S.continuous S.adapted hs hm hc S.initial
    frozen := fun _ ht => RepairedTailSolution.process_frozen hB T a haT hBmeas hBcont hb hσ x₀
      S.process S.continuous S.adapted hs hm hc ht
    moments := RepairedTailSolution.process_slice_moments hB T a haT hBmeas hBcont hb hσ x₀
      S.process S.continuous S.adapted hs hm hc
    coefficient := HorizonCoefficientGluing.glued_coefficient_ae_product a T haT hBmeas
      S.diffusion ψ σ S.process U S.coefficient
      (RepairedTailSolution.diffusionClass_ae_product hB T a haT hBmeas hBcont hb hσ x₀
        S.process S.continuous S.adapted hs hm hc) heq
    equation := ?_ }
  refine HorizonNoiseGluing.equation_of_past_and_tail hB a T haT hBmeas hBcont
    S.diffusion ψ x₀ b S.process U S.equation ?_ heq ?_
  · filter_upwards [RepairedTailSolution.process_integral_equation hB T a haT hBmeas hBcont
      hb hσ x₀ S.process S.continuous S.adapted hs hm hc] with ω hω t ht
    simpa only [min_eq_left ht, timeMeasure_T] using hω t
  · exact ae_of_all _ (RepairedTailSolution.process_drift_integrable hB T a haT hBmeas hBcont
      hb hσ x₀ S.process S.continuous S.adapted hs hm hc)

/-- The constructed extension preserves all old times on one common event. -/
theorem extend_agrees (a T : ℝ≥0) (haT : a ≤ T)
    (S : Solution (μ := μ) a hBmeas b σ x₀)
    (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      (extend hB hBmeas hBcont hb hσ x₀ a T haT S hc).process t ω = S.process t ω :=
  RepairedTailSolution.process_eq_old_before hB T a haT hBmeas hBcont hb hσ x₀
    S.process S.continuous S.adapted (fun t _ => (S.moments t).1)
    (fun t _ => (S.moments t).2) hc

include hB hBcont hb hσ in
/-- Existence on a prescribed finite horizon follows by finitely many actual
tail extensions, using only the Lipschitz constants to select the step size. -/
theorem exists_solution (T : ℝ≥0) : Nonempty (Solution (μ := μ) T hBmeas b σ x₀) := by
  obtain ⟨N, δ, _, hN, hc⟩ := FiniteSubdivision.exists_uniform_step T Lb Lσ
  have hsteps : ∀ n : ℕ, Nonempty (Solution (μ := μ) ((n : ℝ≥0) * δ) hBmeas b σ x₀) := by
    intro n
    induction n with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul] using
        (show Nonempty (Solution (μ := μ) 0 hBmeas b σ x₀) from
          ⟨FiniteHorizonSolution.initial hB 0 hBmeas hBcont hb hσ x₀ (by simp)⟩)
    | succ n ih =>
      obtain ⟨S⟩ := ih
      have hle : (n : ℝ≥0) * δ ≤ ((n + 1 : ℕ) : ℝ≥0) * δ := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (show 0 ≤ δ from bot_le)
      exact ⟨extend hB hBmeas hBcont hb hσ x₀ _ _ hle S
        (FiniteSubdivision.step_contraction n δ Lb Lσ hc)⟩
  simpa only [hN] using hsteps N

include hB hBcont in
/-- Globally clipped CIR coefficients have an actual solution on every fixed
finite horizon, with genuine uniform slice moments and the actual Itô class. -/
theorem exists_clipped_solution (T : ℝ≥0) {F l u : ℝ}
    (hF : 0 < F) (hl : 0 < l) (hlu : l ≤ u) :
    Nonempty (Solution (μ := μ) T hBmeas
      (CIRLocalCoefficients.clippedDrift l u)
      (CIRLocalCoefficients.clippedDiffusion F l u) x₀) :=
  exists_solution hB hBmeas hBcont
    (CIRLocalCoefficients.clippedDrift_lipschitz l u)
    (CIRLocalCoefficients.clippedDiffusion_lipschitz hF hl hlu) x₀ T

end ItoPort.FiniteHorizonContinuation
