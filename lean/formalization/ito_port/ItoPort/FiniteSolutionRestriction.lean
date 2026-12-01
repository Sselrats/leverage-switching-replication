import ItoPort.HorizonRestriction
import ItoPort.HorizonCoefficientGluing
import ItoPort.FiniteHorizonSolution
import ItoPort.PastForcing

/-!
# Restricting actual finite-horizon solutions

A solution on `[0,T]` gives a solution on `[0,a]`, for `a ≤ T`, by freezing
its path at `a` and restricting its actual raw Itô integrand. The equation
follows from proved consistency of the continuous Itô modifications; its
stochastic term is not replaced by an assumed decomposition.
-/

noncomputable section

namespace ItoPort.FiniteSolutionRestriction

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open FiniteHorizonSolution
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- Actual restriction of a constructed solution to a smaller horizon. -/
def restrict (hB : IsPreBrownianReal B μ) (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {x₀ : ℝ}
    (S : Solution (μ := μ) T hBmeas b σ x₀) :
    Solution (μ := μ) a hBmeas b σ x₀ where
  process := PastForcing.frozenPast a S.process
  diffusion := HorizonRestriction.restrict a T haT hBmeas S.diffusion
  momentBound := S.momentBound
  continuous := PastForcing.frozenPast_continuous a S.continuous
  adapted := PastForcing.frozenPast_stronglyAdapted a S.adapted
  initial := by intro ω; simpa only [PastForcing.frozenPast, min_eq_left (show 0 ≤ a from zero_le)] using S.initial ω
  frozen := by
    intro t ht ω
    simp only [PastForcing.frozenPast, min_eq_right ht, min_self]
  moments := fun t => S.moments (min t a)
  coefficient := by
    have hle : (timeMeasure_T a).prod μ ≤ (timeMeasure_T T).prod μ := by
      rw [← HorizonCoefficientGluing.product_restrict_band a T haT]
      exact Measure.restrict_le_self
    have ht : ∀ᵐ z ∂(timeMeasure_T a).prod μ, z.1 ≤ a :=
      Measure.quasiMeasurePreserving_fst.ae
        ((ae_restrict_mem measurableSet_Ioc).mono (fun _ h => h.2))
    filter_upwards [HorizonRestriction.restrict_coeFn_product a T haT hBmeas S.diffusion,
      S.coefficient.filter_mono (ae_mono hle), ht] with z hr hc hz
    rw [hr, hc, PastForcing.frozenPast, min_eq_left hz]
  equation := by
    filter_upwards [S.equation, HorizonRestriction.itoContinuousMod_restrict hB a T haT
      hBmeas hBcont S.diffusion] with ω he hi t ht
    have hd : (∫ s, b (PastForcing.frozenPast a S.process s ω) ∂timeMeasure_T t) =
        ∫ s, b (S.process s ω) ∂timeMeasure_T t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [PastForcing.frozenPast, min_eq_left (hs.2.trans ht)]
    rw [PastForcing.frozenPast_eq_before a ht, hd, hi t ht]
    exact he t (ht.trans haT)

/-- On its retained horizon, the restricted path is exactly the original path. -/
theorem restrict_process_eq (hB : IsPreBrownianReal B μ) (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {x₀ : ℝ}
    (S : Solution (μ := μ) T hBmeas b σ x₀) {t : ℝ≥0} (ht : t ≤ a) (ω : Ω) :
    (restrict hB a T haT hBmeas hBcont S).process t ω = S.process t ω :=
  PastForcing.frozenPast_eq_before a ht ω

end ItoPort.FiniteSolutionRestriction
