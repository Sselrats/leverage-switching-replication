import ItoPort.ItoQuadraticVariation
import ItoPort.ExceptionalQuadrature

/-!
# Actual Itô quadratic variation with exceptional state weights

The weight is a measurable function of a continuous state, continuous away
from an exceptional state set. It need not have left-continuous paths.
Avoidance is required only where the actual volatility is nonzero, which
allows a stopped path to remain at an exceptional state after its exit.

The actual Itô increment energy, centered Brownian sums, and exceptional
quadrature are composed here. No quadratic-variation limit is an input.
-/

noncomputable section
namespace ItoPort.ExceptionalItoQuadraticVariation

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation ItoQuadraticVariation
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The genuine weighted quadratic variation converges with a measurable
piecewise-continuous state weight. The actual volatility remains bounded and
left-continuous; its left sampling is therefore justified. -/
theorem weightedQV_uniform_tendsto (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (σ : ℝ≥0 → Ω → ℝ) (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hσleft : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {K : ℝ} (hK : 0 ≤ K) (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ K)
    {a b : ℝ} {g : ℝ → ℝ} {S : Set ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hg : Measurable g) (hgc : ∀ x ∈ Icc a b, x ∉ S → ContinuousAt g x)
    {L : ℝ} (hL : 0 ≤ L) (hgb : ∀ x ∈ Icc a b, |g x| ≤ L)
    (havoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      σ z.1 z.2 ^ 2 ≠ 0 → X z.1 z.2 ∉ S) :
    TendstoInMeasure μ (fun k => weightedQV (Partition.uniform T k)
      (fun t ω => g (X t ω))
      (itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound))) atTop
      (fun ω => ∫ s, g (X s ω) * σ s ω ^ 2 ∂timeMeasure_T T) := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω => g (X t ω)
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => W t ω * σ t ω ^ 2
  have hW := ExceptionalQuadrature.comp_stronglyAdapted
    (augFiltration (μ := μ) hBmeas) hg hX
  have hWp := ExceptionalQuadrature.comp_stronglyPredictable
    (augFiltration (μ := μ) hBmeas) hg hX hcont
  have hWbound : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω| ≤ L :=
    fun t _ ω => hgb _ (hcompact t ω)
  have hZ : StronglyAdapted (augFiltration (μ := μ) hBmeas) Z :=
    fun t => (hW t).mul ((hσ t).pow 2)
  have hZp : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) Z :=
    hWp.mul ((hσ.isStronglyPredictable_of_leftContinuous hσleft).pow 2)
  have hZbound : ∀ t ∈ Icc 0 T, ∀ ω, |Z t ω| ≤ L * K ^ 2 := by
    intro t ht ω
    dsimp [Z]
    rw [abs_mul, abs_pow, sq_abs]
    apply mul_le_mul (hWbound t ht ω) _ (sq_nonneg _) hL
    nlinarith [hσbound t ht ω, sq_abs (σ t ω), abs_nonneg (σ t ω)]
  have hLK : 0 ≤ L * K ^ 2 := mul_nonneg hL (sq_nonneg _)
  have hactual := actual_frozen_uniform_tendsto hB T hBmeas hBcont
    σ hσ hσleft hK hσbound W hL hWbound
  have hcenter := centered_uniform_tendsto hB T hBmeas Z hZ hLK hZbound
  have hquad := ExceptionalQuadrature.variance_quadrature_square_error_tendsto
    (Partition.uniform T)
    (fun k i => (Partition.uniform_cell_length T k i).le)
    (Partition.uniform_mesh_tendsto T) hcont hcompact hgc
    (augFiltration (μ := μ) hBmeas) hg hX hL hgb σ hσ hσleft hσbound havoid
  have hdrift : TendstoInMeasure μ (fun k ω =>
      (∫ s, leftStep (Partition.uniform T k) Z s ω ∂timeMeasure_T T) -
        ∫ s, Z s ω ∂timeMeasure_T T) atTop 0 := by
    apply tendstoInMeasure_zero_of_square_integral
    · intro k
      have hi := (SolutionDifferenceEnergy.drift_integral_moments T
        (bounded_memLp (μ := μ) _ Z hZp hZbound)).1
      have his := (SolutionDifferenceEnergy.drift_integral_moments T
        (leftStep_memLp (μ := μ) (Partition.uniform T k) _ Z hZ hLK hZbound)).1
      exact (his.sub hi).integrable_sq
    · simpa only [integral_leftStep, Z, W] using hquad
  have heq (k : ℕ) (ω : Ω) : frozenQV B (Partition.uniform T k) W σ ω -
      (∫ s, leftStep (Partition.uniform T k) Z s ω ∂timeMeasure_T T) =
      WeightedQuadraticVariation.errorSum B (Partition.uniform T k).time
        (fun i ω => Z ((Partition.uniform T k).time i.castSucc) ω) ω := by
    rw [integral_leftStep]
    simp only [frozenQV, WeightedQuadraticVariation.errorSum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [Z, increment, WeightedQuadraticVariation.centeredSquare]
    ring
  have hsum := add_tendstoInMeasure_zero (add_tendstoInMeasure_zero hactual hcenter) hdrift
  apply tendstoInMeasure_of_sub_zero
  apply hsum.congr_left
  intro k
  exact Eventually.of_forall fun ω => by
    dsimp only
    rw [← heq k ω]
    dsimp [Z, W]
    ring

end ItoPort.ExceptionalItoQuadraticVariation
