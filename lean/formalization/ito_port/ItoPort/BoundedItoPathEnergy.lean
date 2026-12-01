import ItoPort.ItoPartitionEnergy
import ItoPort.DriftQuadraticVariation

/-!
# Uniform expected quadratic variation for an actual bounded Itô path

The state equation is an input integral equation, not a nonlinear Itô formula.
Its noise is the existing constructed continuous Itô integral. The equation,
the bounded drift and the proved exact noise energy give a partition-independent
expected quadratic-variation bound. This supplies the integrability and tightness
inputs for the separate Taylor remainder argument.
-/

noncomputable section

namespace ItoPort.BoundedItoPathEnergy

open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open ItoPartitionApproximation DriftQuadraticVariation
open scoped NNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

def stateQV {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (X (p.time i.succ) ω - X (p.time i.castSucc) ω) ^ 2

theorem drift_qv_le_horizon {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    {b : ℝ≥0 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hb : AEStronglyMeasurable b (timeMeasure_T T))
    (hbound : ∀ᵐ s ∂timeMeasure_T T, |b s| ≤ K) :
    (∑ i : Fin n, (drift b (p.time i.succ) - drift b (p.time i.castSucc)) ^ 2) ≤
      K ^ 2 * (T : ℝ) ^ 2 := by
  have hsum : (∑ i : Fin n, timeIncrement p.time i) = (T : ℝ) := by
    rw [sum_timeIncrement, p.last, p.first]
    simp
  calc
    _ ≤ ∑ i : Fin n, K ^ 2 * timeIncrement p.time i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have he := abs_drift_sub_le (p.left_le_right i) (p.node_mem i.succ).2 hb hbound
      have hp := mul_nonneg hK (timeIncrement_nonneg p.monotone i)
      simpa only [sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _) hp).2 he
    _ = K ^ 2 * ∑ i : Fin n, timeIncrement p.time i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ K ^ 2 * (∑ i : Fin n, timeIncrement p.time i) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => timeIncrement_nonneg p.monotone i)
        (sq_nonneg K)
    _ = _ := by rw [hsum]

theorem stateQV_integrable {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    {L : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ L) :
    Integrable (stateQV p X) μ := by
  apply integrable_finsetSum
  intro i _
  have hs (t : ℝ≥0) (ht : t ∈ Icc 0 T) : MemLp (X t) 2 μ :=
    MemLp.of_bound (hX t).aestronglyMeasurable L
      (ae_of_all μ fun ω => by simpa only [Real.norm_eq_abs] using hbound t ht ω)
  exact ((hs _ (p.node_mem _)).sub (hs _ (p.node_mem _))).integrable_sq

theorem stateQV_bound_ae (hBmeas : ∀ t, Measurable (B t))
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (X b : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ ω, AEStronglyMeasurable (fun s => b s ω) (timeMeasure_T T))
    (hbound : ∀ ω, ∀ᵐ s ∂timeMeasure_T T, |b s ω| ≤ K)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + drift (fun s => b s ω) t + itoContinuousMod T hBmeas φ t ω) :
    ∀ᵐ ω ∂μ, stateQV p X ω ≤
      2 * K ^ 2 * (T : ℝ) ^ 2 +
        2 * ∑ i : Fin n, (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
          itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2 := by
  filter_upwards [heq] with ω heq
  have hd := drift_qv_le_horizon p hK (hb ω) (hbound ω)
  calc
    stateQV p X ω ≤ ∑ i : Fin n,
        (2 * (drift (fun s => b s ω) (p.time i.succ) -
          drift (fun s => b s ω) (p.time i.castSucc)) ^ 2 +
        2 * (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
          itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [heq _ (p.node_mem _).2, heq _ (p.node_mem _).2]
      nlinarith [sq_nonneg ((drift (fun s => b s ω) (p.time i.succ) -
        drift (fun s => b s ω) (p.time i.castSucc)) -
        (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
          itoContinuousMod T hBmeas φ (p.time i.castSucc) ω))]
    _ = 2 * (∑ i : Fin n, (drift (fun s => b s ω) (p.time i.succ) -
          drift (fun s => b s ω) (p.time i.castSucc)) ^ 2) +
        2 * ∑ i : Fin n, (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
          itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by linarith

/-- The genuine bound needed for a tightness-based Taylor argument. -/
theorem integral_stateQV_le (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (X b : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hX : ∀ t, Measurable (X t))
    {L : ℝ} (hXbound : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ L)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ ω, AEStronglyMeasurable (fun s => b s ω) (timeMeasure_T T))
    (hbound : ∀ ω, ∀ᵐ s ∂timeMeasure_T T, |b s ω| ≤ K)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + drift (fun s => b s ω) t + itoContinuousMod T hBmeas φ t ω) :
    (∫ ω, stateQV p X ω ∂μ) ≤ 2 * K ^ 2 * (T : ℝ) ^ 2 + 2 * ‖φ‖ ^ 2 := by
  have hnoise := ItoPartitionEnergy.sum_increment_sq_integrable hB p hBmeas hBcont φ
  calc
    _ ≤ ∫ ω, (2 * K ^ 2 * (T : ℝ) ^ 2 +
        2 * ∑ i : Fin n, (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
          itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2) ∂μ :=
      integral_mono_ae (stateQV_integrable p X hX hXbound)
        ((integrable_const _).add (hnoise.const_mul 2))
        (stateQV_bound_ae hBmeas p X b x₀ φ hK hb hbound heq)
    _ = _ := by
      rw [integral_add (integrable_const _) (hnoise.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        ItoPartitionEnergy.integral_sum_increment_sq hB p hBmeas hBcont φ]

end ItoPort.BoundedItoPathEnergy
