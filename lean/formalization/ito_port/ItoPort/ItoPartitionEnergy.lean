import ItoPort.ItoPartitionApproximation
import ItoPort.FilteredItoMartingale
import ItoPort.PartitionItoSum

/-!
# Actual Itô increment energy on finite deterministic partitions

The continuous representative is linked at each endpoint to the constructed
L² Itô process. Conditional L² projection proves its genuine increment
orthogonality. Telescoping these exact increment energies gives the partition
identity and controls the sum of local approximation errors uniformly in the
number of cells.
-/

noncomputable section

namespace ItoPort.ItoPartitionEnergy

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPort.ItoPartitionApproximation
open scoped NNReal ENNReal BigOperators Topology InnerProductSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The actual conditional L² projections have the martingale covariance
identity. No increment-energy equality is an input. -/
theorem process_inner (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ⟪itoProcessCLM hB T t hBmeas φ, itoProcessCLM hB T s hBmeas φ⟫_ℝ =
      ‖itoProcessCLM hB T s hBmeas φ‖ ^ 2 := by
  have hm := itoProcessCLM_aeStronglyMeasurable hB T s hBmeas φ
  have hs := inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ)
    ((natFiltration hBmeas).le s) (itoIntegralCLM_T hB T hBmeas φ)
    (itoProcessCLM hB T s hBmeas φ) hm
  have ht := inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ)
    ((natFiltration hBmeas).le t) (itoIntegralCLM_T hB T hBmeas φ)
    (itoProcessCLM hB T s hBmeas φ) (hm.mono ((natFiltration hBmeas).mono hst))
  rw [← itoProcessCLM_eq_condExpL2 hB T s hBmeas φ] at hs
  rw [← itoProcessCLM_eq_condExpL2 hB T t hBmeas φ] at ht
  rw [ht, ← hs, real_inner_self_eq_norm_sq]

/-- Actual increments on separated deterministic intervals are orthogonal. -/
theorem process_increments_orthogonal (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {r s t u : ℝ≥0} (hrs : r ≤ s) (hst : s ≤ t) (htu : t ≤ u) :
    ⟪itoProcessCLM hB T u hBmeas φ - itoProcessCLM hB T t hBmeas φ,
      itoProcessCLM hB T s hBmeas φ - itoProcessCLM hB T r hBmeas φ⟫_ℝ = 0 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    process_inner hB T hBmeas φ (hst.trans htu),
    process_inner hB T hBmeas φ (hrs.trans (hst.trans htu)),
    process_inner hB T hBmeas φ hst, process_inner hB T hBmeas φ (hrs.trans hst)]
  ring

/-- Each actual L² increment has precisely the difference of its endpoint
energies. This is the telescoping identity behind the partition estimate. -/
theorem process_increment_norm_sq (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ‖itoProcessCLM hB T t hBmeas φ - itoProcessCLM hB T s hBmeas φ‖ ^ 2 =
      ‖itoProcessCLM hB T t hBmeas φ‖ ^ 2 - ‖itoProcessCLM hB T s hBmeas φ‖ ^ 2 := by
  rw [norm_sub_sq_real, process_inner hB T hBmeas φ hst]
  ring

/-- The chosen continuous process has the actual L² increment as its version
at any two horizon endpoints. -/
theorem continuous_increment_ae_eq (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    (fun ω => itoContinuousMod T hBmeas φ t ω - itoContinuousMod T hBmeas φ s ω) =ᵐ[μ]
      (fun ω => (itoProcessCLM hB T t hBmeas φ -
        itoProcessCLM hB T s hBmeas φ : Lp ℝ 2 μ) ω) := by
  filter_upwards [itoContinuousMod_modification hB T hBmeas hBcont φ ht,
    itoContinuousMod_modification hB T hBmeas hBcont φ hs,
    Lp.coeFn_sub (itoProcessCLM hB T t hBmeas φ) (itoProcessCLM hB T s hBmeas φ)]
    with ω hωt hωs hωsub
  rw [hωt, hωs, hωsub]
  rfl

theorem continuous_increment_memLp_two (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    MemLp (fun ω => itoContinuousMod T hBmeas φ t ω -
      itoContinuousMod T hBmeas φ s ω) 2 μ :=
  (Lp.memLp _).ae_eq (continuous_increment_ae_eq hB T hBmeas hBcont φ hs ht).symm

/-- The actual continuous increments have the projection-derived energy. -/
theorem continuous_increment_second_moment (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    (∫ ω, (itoContinuousMod T hBmeas φ t ω - itoContinuousMod T hBmeas φ s ω) ^ 2 ∂μ) =
      ‖itoProcessCLM hB T t hBmeas φ‖ ^ 2 - ‖itoProcessCLM hB T s hBmeas φ‖ ^ 2 := by
  calc
    _ = ∫ ω, ((itoProcessCLM hB T t hBmeas φ - itoProcessCLM hB T s hBmeas φ) ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [continuous_increment_ae_eq hB T hBmeas hBcont φ (hst.trans ht) ht]
        with ω hω
      rw [hω]
    _ = ‖itoProcessCLM hB T t hBmeas φ - itoProcessCLM hB T s hBmeas φ‖ ^ 2 :=
      (lp_two_norm_sq _).symm
    _ = _ := process_increment_norm_sq hB T hBmeas φ hst

/-- Summing the actual continuous increment energies on a covering partition
is exactly the original integrand norm squared, regardless of its cell count. -/
theorem sum_increment_second_moment (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (∑ i : Fin n, ∫ ω, (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
      itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2 ∂μ) = ‖φ‖ ^ 2 := by
  simp_rw [continuous_increment_second_moment hB T hBmeas hBcont φ
    (p.left_le_right _) (p.node_mem _).2]
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ (fun i : Fin (n + 1) =>
    ‖itoProcessCLM hB T (p.time i) hBmeas φ‖ ^ 2)
  have h2 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) =>
    ‖itoProcessCLM hB T (p.time i) hBmeas φ‖ ^ 2)
  rw [p.first, itoProcessCLM_zero_time, norm_zero, zero_pow (by decide)] at h1
  rw [p.last, itoProcessCLM_norm_terminal] at h2
  linarith

/-- The realized finite sum of squared increments is genuinely integrable. -/
theorem sum_increment_sq_integrable (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Integrable (fun ω => ∑ i : Fin n,
      (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
        itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2) μ :=
  integrable_finsetSum _ fun _i _ =>
    (continuous_increment_memLp_two hB T hBmeas hBcont φ
      (p.node_mem _).2 (p.node_mem _).2).integrable_sq

/-- An expectation of the actual realized quadratic-variation sum. -/
theorem integral_sum_increment_sq (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (∫ ω, ∑ i : Fin n, (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
      itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2 ∂μ) = ‖φ‖ ^ 2 := by
  rw [integral_finsetSum _ (fun i _ => (continuous_increment_memLp_two hB T hBmeas hBcont φ
    (p.node_mem _).2 (p.node_mem _).2).integrable_sq)]
  exact sum_increment_second_moment hB p hBmeas hBcont φ

/-- An almost surely bounded actual integrand has the expected deterministic
finite-horizon energy bound. -/
theorem raw_norm_sq_le_of_bound (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |φ z| ≤ K) :
    ‖φ‖ ^ 2 ≤ K ^ 2 * T := by
  rw [TailDriftBounds.norm_sq_eq_prod_integral]
  have hp := memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp φ)
  calc
    _ ≤ ∫ _ : ℝ≥0 × Ω, K ^ 2 ∂(timeMeasure_T T).prod μ := by
      apply integral_mono_ae hp.integrable_sq (integrable_const _)
      filter_upwards [hbound] with z hz
      nlinarith [sq_abs (φ z), abs_nonneg (φ z)]
    _ = K ^ 2 * T := by
      rw [integral_prod _ (integrable_const _)]
      simp [integral_const, Measure.real_def, timeMeasure_T, timeMeasure_Ioc, mul_comm]

/-- Genuine actual quadratic-variation sums have a uniform expectation bound
when the coefficient is bounded on the horizon. -/
theorem integral_sum_increment_sq_le_of_bound (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |φ z| ≤ K) :
    (∫ ω, ∑ i : Fin n, (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
      itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) ^ 2 ∂μ) ≤ K ^ 2 * T := by
  rw [integral_sum_increment_sq hB p hBmeas hBcont]
  exact raw_norm_sq_le_of_bound T hBmeas φ hK hbound

/-- The bound for the actual raw class is derived from the given bounded
augmented-adapted coefficient, using its proved product-measure representative. -/
theorem coefficientClass_norm_sq_le (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    ‖coefficientClass T hBmeas H hH hleft hbound‖ ^ 2 ≤ K ^ 2 * T := by
  apply raw_norm_sq_le_of_bound T hBmeas _ hK
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [coefficientClass_ae_eq T hBmeas H hH hleft hbound, ht] with z hz hzt
  rw [hz]
  exact hbound z.1 ⟨hzt.1.le, hzt.2⟩ z.2

/-- Fixed-time subtraction of actual continuous versions agrees almost surely
with the continuous version of the difference integrand. -/
theorem continuous_sub_ae_eq (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω => itoContinuousMod T hBmeas φ t ω -
      itoContinuousMod T hBmeas ψ t ω) =ᵐ[μ]
      itoContinuousMod T hBmeas (φ - ψ) t := by
  filter_upwards [itoContinuousMod_modification hB T hBmeas hBcont φ ht,
    itoContinuousMod_modification hB T hBmeas hBcont ψ ht,
    itoContinuousMod_modification hB T hBmeas hBcont (φ - ψ) ht,
    Lp.coeFn_sub (itoProcessCLM hB T t hBmeas φ) (itoProcessCLM hB T t hBmeas ψ)]
    with ω hφ hψ hsub hcoe
  rw [hφ, hψ, hsub, map_sub]
  exact hcoe.symm

/-- Local errors between actual continuous processes are actual increments of
the difference integrand. -/
theorem continuous_increment_sub_ae_eq (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T) :
    (fun ω => (itoContinuousMod T hBmeas φ t ω - itoContinuousMod T hBmeas φ s ω) -
      (itoContinuousMod T hBmeas ψ t ω - itoContinuousMod T hBmeas ψ s ω)) =ᵐ[μ]
      (fun ω => itoContinuousMod T hBmeas (φ - ψ) t ω -
        itoContinuousMod T hBmeas (φ - ψ) s ω) := by
  filter_upwards [continuous_sub_ae_eq hB T hBmeas hBcont φ ψ hs,
    continuous_sub_ae_eq hB T hBmeas hBcont φ ψ ht] with ω hωs hωt
  linarith

/-- The local approximation error has an exact energy identity on every
partition, with a bound independent of the number of cells. -/
theorem sum_difference_increment_second_moment (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (∑ i : Fin n, ∫ ω,
      ((itoContinuousMod T hBmeas φ (p.time i.succ) ω -
        itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) -
       (itoContinuousMod T hBmeas ψ (p.time i.succ) ω -
        itoContinuousMod T hBmeas ψ (p.time i.castSucc) ω)) ^ 2 ∂μ) =
      ‖φ - ψ‖ ^ 2 := by
  rw [← sum_increment_second_moment hB p hBmeas hBcont (φ - ψ)]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [continuous_increment_sub_ae_eq hB T hBmeas hBcont φ ψ
    (p.node_mem i.castSucc).2 (p.node_mem i.succ).2] with ω hω
  rw [hω]

/-- The expectation of the realized sum of local square errors equals the
actual integrand L² error. -/
theorem integral_sum_difference_increment_sq (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (∫ ω, ∑ i : Fin n,
      ((itoContinuousMod T hBmeas φ (p.time i.succ) ω -
        itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) -
       (itoContinuousMod T hBmeas ψ (p.time i.succ) ω -
        itoContinuousMod T hBmeas ψ (p.time i.castSucc) ω)) ^ 2 ∂μ) =
      ‖φ - ψ‖ ^ 2 := by
  rw [integral_finsetSum _ (fun i _ => ((continuous_increment_memLp_two
    hB T hBmeas hBcont φ (p.node_mem i.castSucc).2 (p.node_mem i.succ).2).sub
    (continuous_increment_memLp_two hB T hBmeas hBcont ψ
      (p.node_mem i.castSucc).2 (p.node_mem i.succ).2)).integrable_sq)]
  exact sum_difference_increment_second_moment hB p hBmeas hBcont φ ψ

/-- Integrand L² approximation controls the sum of actual local square errors
even when the number of partition cells grows. The preceding exact projection
identity, rather than terminal convergence alone, justifies this limit. -/
theorem difference_increment_energy_tendsto (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (ψ : ℕ → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => ∫ ω, ∑ i : Fin (m k),
      ((itoContinuousMod T hBmeas φ ((p k).time i.succ) ω -
        itoContinuousMod T hBmeas φ ((p k).time i.castSucc) ω) -
       (itoContinuousMod T hBmeas (ψ k) ((p k).time i.succ) ω -
        itoContinuousMod T hBmeas (ψ k) ((p k).time i.castSucc) ω)) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  simp_rw [integral_sum_difference_increment_sq hB _ hBmeas hBcont]
  simpa using
    ((tendsto_const_nhds (x := φ)).sub hψ).norm.pow 2

/-- Bounded adapted left-continuous coefficients satisfy the actual local
Itô increment error limit along every refining deterministic partition. -/
theorem step_difference_increment_energy_tendsto (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, ∑ i : Fin (m k),
      ((itoContinuousMod T hBmeas (coefficientClass T hBmeas H hH hleft hbound)
          ((p k).time i.succ) ω -
        itoContinuousMod T hBmeas (coefficientClass T hBmeas H hH hleft hbound)
          ((p k).time i.castSucc) ω) -
       (itoContinuousMod T hBmeas (stepClass (p k) hBmeas H hH hK hbound)
          ((p k).time i.succ) ω -
        itoContinuousMod T hBmeas (stepClass (p k) hBmeas H hH hK hbound)
          ((p k).time i.castSucc) ω)) ^ 2 ∂μ)
      atTop (𝓝 0) :=
  difference_increment_energy_tendsto hB p hBmeas hBcont _ _
    (tendsto_stepClass p hBmeas H hH hleft hK hbound hmesh hδ)

/-- The actual Itô increment minus the coefficient frozen at the cell's left
endpoint times the actual Brownian increment. -/
def incrementError {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (H : ℝ≥0 → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
    itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) -
  H (p.time i.castSucc) ω * (B (p.time i.succ) ω - B (p.time i.castSucc) ω)

/-- Each literal frozen-coefficient local error is genuinely square integrable. -/
theorem incrementError_memLp_two (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (i : Fin n) :
    MemLp (incrementError p hBmeas φ H i) 2 μ := by
  have hm := (continuous_increment_memLp_two hB T hBmeas hBcont φ
    (p.node_mem i.castSucc).2 (p.node_mem i.succ).2).sub
      (continuous_increment_memLp_two hB T hBmeas hBcont
        (stepClass p hBmeas H hH hK hbound)
        (p.node_mem i.castSucc).2 (p.node_mem i.succ).2)
  apply hm.ae_eq
  filter_upwards [PartitionItoSum.continuousMod_stepClass_increments hB p hBmeas
    hBcont H hH hK hbound] with ω hω
  simp only [Pi.sub_apply, incrementError, hω i]

/-- The realized sum of literal local square errors is integrable. -/
theorem sum_incrementError_sq_integrable (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Integrable (fun ω => ∑ i : Fin n, incrementError p hBmeas φ H i ω ^ 2) μ :=
  integrable_finsetSum _ fun i _ =>
    (incrementError_memLp_two hB p hBmeas hBcont φ H hH hK hbound i).integrable_sq

/-- The literal local error squares sum to exactly the actual integrand error
energy. This uses both actual increment orthogonality and the constructed
Itô identity for each augmented-adapted left-step cell. -/
theorem integral_sum_incrementError_sq (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    (∫ ω, ∑ i : Fin n, incrementError p hBmeas φ H i ω ^ 2 ∂μ) =
      ‖φ - stepClass p hBmeas H hH hK hbound‖ ^ 2 := by
  rw [← integral_sum_difference_increment_sq hB p hBmeas hBcont φ
    (stepClass p hBmeas H hH hK hbound)]
  apply integral_congr_ae
  filter_upwards [PartitionItoSum.continuousMod_stepClass_increments hB p hBmeas
    hBcont H hH hK hbound] with ω hω
  apply Finset.sum_congr rfl
  intro i _
  simp only [incrementError, hω i]

/-- Freezing an actual bounded adapted left-continuous diffusion coefficient
on refining cells gives vanishing expected sum of local square errors. -/
theorem frozen_error_energy_tendsto (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ∫ ω, ∑ i : Fin (m k),
      incrementError (p k) hBmeas (coefficientClass T hBmeas H hH hleft hbound) H i ω ^ 2 ∂μ)
      atTop (𝓝 0) := by
  simp_rw [integral_sum_incrementError_sq hB _ hBmeas hBcont _ H hH hK hbound]
  simpa using ((tendsto_const_nhds (x := coefficientClass T hBmeas H hH hleft hbound)).sub
    (tendsto_stepClass p hBmeas H hH hleft hK hbound hmesh hδ)).norm.pow 2

/-- A concrete uniform sequence requires no mesh or approximation-existence
assumption, including when the horizon is zero. -/
theorem uniform_frozen_error_energy_tendsto (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Tendsto (fun k => ∫ ω, ∑ i : Fin (k + 1),
      incrementError (Partition.uniform T k) hBmeas
        (coefficientClass T hBmeas H hH hleft hbound) H i ω ^ 2 ∂μ)
      atTop (𝓝 0) :=
  frozen_error_energy_tendsto hB (Partition.uniform T) hBmeas hBcont H hH hleft hK hbound
    (fun k i => (Partition.uniform_cell_length T k i).le) (Partition.uniform_mesh_tendsto T)

end ItoPort.ItoPartitionEnergy
