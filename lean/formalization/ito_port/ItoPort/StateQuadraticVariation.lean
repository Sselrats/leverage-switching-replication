import ItoPort.BoundedItoPathEnergy
import ItoPort.TightProductLimit

/-!
# Removing the actual bounded drift from weighted quadratic variation

The difference of squared state and noise increments factors as their
difference times their sum. The actual integral equation makes the first
factor a bounded-drift increment. The exact Itô energy and the independently
proved state energy bound control the second factor in expectation.
-/

noncomputable section

namespace ItoPort.StateQuadraticVariation

open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open ItoPartitionApproximation DriftQuadraticVariation BoundedItoPathEnergy
open scoped NNReal BigOperators Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

theorem weighted_state_noise_difference_tendsto
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    {T : ℝ≥0} {n : ℕ → ℕ} (p : ∀ k, Partition T (n k))
    (X b : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hX : ∀ t, Measurable (X t))
    {L : ℝ} (hXbound : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ L)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ ω, AEStronglyMeasurable (fun s => b s ω) (timeMeasure_T T))
    (hbound : ∀ ω, ∀ᵐ s ∂timeMeasure_T T, |b s ω| ≤ K)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + drift (fun s => b s ω) t + itoContinuousMod T hBmeas φ t ω)
    (W : (k : ℕ) → Fin (n k) → Ω → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hW : ∀ k, ∀ᵐ ω ∂μ, ∀ i, |W k i ω| ≤ C)
    (hmesh : Tendsto (fun k => (mesh (p k).time : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun k ω =>
      (∑ i : Fin (n k), W k i ω * (X ((p k).time i.succ) ω -
        X ((p k).time i.castSucc) ω) ^ 2) -
      ∑ i : Fin (n k), W k i ω * (itoContinuousMod T hBmeas φ ((p k).time i.succ) ω -
        itoContinuousMod T hBmeas φ ((p k).time i.castSucc) ω) ^ 2) atTop 0 := by
  let A : (k : ℕ) → Fin (n k) → Ω → ℝ := fun k i ω =>
    X ((p k).time i.succ) ω - X ((p k).time i.castSucc) ω
  let M : (k : ℕ) → Fin (n k) → Ω → ℝ := fun k i ω =>
    itoContinuousMod T hBmeas φ ((p k).time i.succ) ω -
      itoContinuousMod T hBmeas φ ((p k).time i.castSucc) ω
  have hX2 (t : ℝ≥0) (ht : t ∈ Icc 0 T) : MemLp (X t) 2 μ :=
    MemLp.of_bound (hX t).aestronglyMeasurable L
      (ae_of_all μ fun ω => by simpa only [Real.norm_eq_abs] using hXbound t ht ω)
  have hA (k : ℕ) (i : Fin (n k)) : MemLp (A k i) 2 μ :=
    (hX2 _ ((p k).node_mem _)).sub (hX2 _ ((p k).node_mem _))
  have hM (k : ℕ) (i : Fin (n k)) : MemLp (M k i) 2 μ :=
    ItoPartitionEnergy.continuous_increment_memLp_two hB T hBmeas hBcont φ
      ((p k).node_mem _).2 ((p k).node_mem _).2
  have hdmeas (k : ℕ) :
      AEStronglyMeasurable (fun ω => ∑ i, (A k i ω - M k i ω) ^ 2) μ :=
    (integrable_finsetSum _ fun i _ => ((hA k i).sub (hM k i)).integrable_sq).aestronglyMeasurable
  have hdlim : ∀ᵐ ω ∂μ,
      Tendsto (fun k => ∑ i : Fin (n k), (A k i ω - M k i ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [heq] with ω he
    have hd := drift_quadraticVariation_tendsto_zero n (fun k => (p k).time)
      (fun k => (p k).monotone) (fun k => (p k).last.le) hK (hb ω) (hbound ω) hmesh
    convert hd using 1
    funext k
    apply Finset.sum_congr rfl
    intro i _
    dsimp [A, M, TaylorPartition.increment]
    rw [he _ ((p k).node_mem _).2, he _ ((p k).node_mem _).2]
    ring
  have hd : TendstoInMeasure μ
      (fun k ω => ∑ i : Fin (n k), (A k i ω - M k i ω) ^ 2) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae hdmeas hdlim
  have hz (k : ℕ) : Integrable (fun ω => ∑ i : Fin (n k), (A k i ω + M k i ω) ^ 2) μ :=
    integrable_finsetSum _ fun i _ => ((hA k i).add (hM k i)).integrable_sq
  have hzbound (k : ℕ) :
      (∫ ω, ∑ i : Fin (n k), (A k i ω + M k i ω) ^ 2 ∂μ) ≤
        4 * K ^ 2 * (T : ℝ) ^ 2 + 6 * ‖φ‖ ^ 2 := by
    have hnoise := ItoPartitionEnergy.sum_increment_sq_integrable hB (p k) hBmeas hBcont φ
    have hstate := stateQV_integrable (μ := μ) (p k) X hX hXbound
    have hstatebound := integral_stateQV_le hB hBmeas hBcont (p k) X b x₀ φ
      hX hXbound hK hb hbound heq
    have hnoiseeq := ItoPartitionEnergy.integral_sum_increment_sq hB (p k) hBmeas hBcont φ
    have hu :
        (∫ ω, ∑ i : Fin (n k), (A k i ω + M k i ω) ^ 2 ∂μ) ≤
        2 * (∫ ω, stateQV (p k) X ω ∂μ) + 2 * ‖φ‖ ^ 2 := by
      calc
        _ ≤ ∫ ω, (2 * stateQV (p k) X ω + 2 * ∑ i : Fin (n k), M k i ω ^ 2) ∂μ := by
          apply integral_mono (hz k) ((hstate.const_mul 2).add (hnoise.const_mul 2))
          intro ω
          change (∑ i : Fin (n k), (A k i ω + M k i ω) ^ 2) ≤
            2 * stateQV (p k) X ω + 2 * ∑ i : Fin (n k), M k i ω ^ 2
          simp only [stateQV, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i _
          change (A k i ω + M k i ω) ^ 2 ≤ 2 * A k i ω ^ 2 + 2 * M k i ω ^ 2
          nlinarith [sq_nonneg (A k i ω - M k i ω)]
        _ = _ := by
          rw [integral_add (hstate.const_mul 2) (hnoise.const_mul 2)]
          simp only [integral_const_mul]
          rw [show (∫ ω, ∑ i : Fin (n k), M k i ω ^ 2 ∂μ) = ‖φ‖ ^ 2 from hnoiseeq]
    linarith
  have hc := TightProductLimit.weighted_cross_tendstoInMeasure_of_integral_bound
    n W (fun k i ω => A k i ω - M k i ω) (fun k i ω => A k i ω + M k i ω)
    hC (by positivity : 0 ≤ 4 * K ^ 2 * (T : ℝ) ^ 2 + 6 * ‖φ‖ ^ 2)
    hW hd hz hzbound
  apply hc.congr (fun k => ae_of_all μ fun ω => ?_) EventuallyEq.rfl
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [A, M]
  ring

end ItoPort.StateQuadraticVariation
