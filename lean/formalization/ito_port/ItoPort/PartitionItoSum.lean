import ItoPort.ItoPartitionApproximation
import ItoPort.AugmentedPastFactor
import ItoPort.AugmentedItoCell

/-!
# Actual Brownian left sums and their Itô L² limit

Each augmented past factor is replaced by the already constructed bounded raw
representative on its cell. Ordinary product-a.e. equality and raw measurability
identify the finite sum of these classes with the actual left-step class.
Linearity of the existing Itô operator then identifies its output with the
literal Brownian increment sum.

The mean-square and L² limits follow from the proved left-step approximation,
not from an assumed stochastic integration or change-of-variables formula.
-/

noncomputable section

namespace ItoPort.PartitionItoSum

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open ItoPartitionApproximation
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The literal left-factor Brownian increment sum. -/
def brownianSum (B : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} {n : ℕ}
    (p : Partition T n) (H : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, H (p.time i.castSucc) ω * (B (p.time i.succ) ω - B (p.time i.castSucc) ω)

/-- The existing raw elementary class for one augmented past factor. -/
def cellClass {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (i : Fin n) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  AugmentedPastFactor.stepClass T hBmeas (p.left_le_right i) (p.node_mem i.succ).2
    (H (p.time i.castSucc)) K hK

theorem cellClass_ae_eq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (i : Fin n) :
    ⇑(cellClass (μ := μ) p hBmeas H K hK i) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => (Ioc (p.time i.castSucc) (p.time i.succ)).indicator
        (fun _ => H (p.time i.castSucc) z.2) z.1 :=
  AugmentedPastFactor.stepClass_ae_eq T hBmeas (p.left_le_right i) (p.node_mem i.succ).2
    (H (p.time i.castSucc)) K hK (hH _)
    (Eventually.of_forall (hbound _ (p.node_mem i.castSucc)))

/-- Equality of actual raw L² classes is recovered from ordinary product-a.e.
equality only after checking that both representatives are raw measurable. -/
theorem stepClass_eq_sum_cellClass {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    stepClass p hBmeas H hH hK hbound = ∑ i : Fin n, cellClass (μ := μ) p hBmeas H K hK i := by
  classical
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  have hcells : ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i : Fin n,
      cellClass (μ := μ) p hBmeas H K hK i z =
        (Ioc (p.time i.castSucc) (p.time i.succ)).indicator
          (fun _ => H (p.time i.castSucc) z.2) z.1 :=
    ae_all_iff.mpr (fun i => cellClass_ae_eq p hBmeas H hH hK hbound i)
  filter_upwards [stepClass_ae_eq p hBmeas H hH hK hbound,
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (Lp.coeFn_fun_finsetSum Finset.univ (cellClass (μ := μ) p hBmeas H K hK)), hcells]
    with z hstep hsum hc
  rw [hsum, hstep]
  change leftStep p H z.1 z.2 = ∑ i : Fin n, cellClass (μ := μ) p hBmeas H K hK i z
  exact Finset.sum_congr rfl (fun i _ => (hc i).symm)

/-- The actual terminal Itô operator applied to the left-step class is the
literal finite Brownian sum, including for augmented past factors. -/
theorem itoIntegral_stepClass_ae_sum (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    ⇑(itoIntegralCLM_T hB T hBmeas (stepClass p hBmeas H hH hK hbound)) =ᵐ[μ]
      brownianSum B p H := by
  classical
  rw [stepClass_eq_sum_cellClass (μ := μ) p hBmeas H hH hK hbound, map_sum]
  have hcells : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      itoIntegralCLM_T hB T hBmeas (cellClass (μ := μ) p hBmeas H K hK i) ω =
        H (p.time i.castSucc) ω * (B (p.time i.succ) ω - B (p.time i.castSucc) ω) :=
    ae_all_iff.mpr (fun i =>
      AugmentedPastFactor.itoIntegral_stepClass hB T hBmeas
        (p.left_le_right i) (p.node_mem i.succ).2
        (H (p.time i.castSucc)) K hK (hH _)
        (Eventually.of_forall (hbound _ (p.node_mem i.castSucc))))
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => itoIntegralCLM_T hB T hBmeas (cellClass (μ := μ) p hBmeas H K hK i)), hcells]
    with ω hs hc
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ => hc i)

/-- The literal Brownian sum has genuine second moments. -/
theorem brownianSum_memLp (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    MemLp (brownianSum B p H) 2 μ :=
  (Lp.memLp _).ae_eq (itoIntegral_stepClass_ae_sum hB p hBmeas H hH hK hbound)

/-- The L² random variable represented by the literal Brownian sum. -/
def sumLp (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Lp ℝ 2 μ :=
  (brownianSum_memLp hB p hBmeas H hH hK hbound).toLp (brownianSum B p H)

theorem sumLp_ae_eq (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    ⇑(sumLp hB p hBmeas H hH hK hbound) =ᵐ[μ] brownianSum B p H :=
  (brownianSum_memLp hB p hBmeas H hH hK hbound).coeFn_toLp

theorem sumLp_eq_itoIntegral (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    sumLp hB p hBmeas H hH hK hbound =
      itoIntegralCLM_T hB T hBmeas (stepClass p hBmeas H hH hK hbound) := by
  apply Lp.ext
  exact (sumLp_ae_eq hB p hBmeas H hH hK hbound).trans
    (itoIntegral_stepClass_ae_sum hB p hBmeas H hH hK hbound).symm

/-- Restricting the actual full left-step class to one partition cell recovers
exactly its single-cell class. This uses the literal nonoverlapping cell geometry. -/
theorem restricted_stepClass_eq_cellClass {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (i : Fin n) :
    AugmentedItoCell.cellClass T (p.time i.castSucc) (p.time i.succ) hBmeas
      (stepClass p hBmeas H hH hK hbound) = cellClass (μ := μ) p hBmeas H K hK i := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  filter_upwards [AugmentedItoCell.cellClass_ae_eq_product T
    (p.time i.castSucc) (p.time i.succ) (p.left_le_right i) hBmeas
    (stepClass p hBmeas H hH hK hbound),
    stepClass_ae_eq p hBmeas H hH hK hbound,
    cellClass_ae_eq p hBmeas H hH hK hbound i] with z hr hs hc
  rw [hr, hc]
  by_cases hz : z.1 ∈ Ioc (p.time i.castSucc) (p.time i.succ)
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    change stepClass p hBmeas H hH hK hbound z = leftStep p H z.1 z.2 at hs
    exact hs.trans (leftStep_eq_of_mem p H hz z.2)
  · simp only [indicator_of_notMem hz]

/-- The actual L² Itô process increment on each partition cell equals the
left-factor Brownian increment, also for augmented adapted factors. -/
theorem process_increment_stepClass (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (i : Fin n) :
    (fun ω =>
      itoProcessCLM hB T (p.time i.succ) hBmeas (stepClass p hBmeas H hH hK hbound) ω -
      itoProcessCLM hB T (p.time i.castSucc) hBmeas (stepClass p hBmeas H hH hK hbound) ω)
      =ᵐ[μ] fun ω =>
        H (p.time i.castSucc) ω * (B (p.time i.succ) ω - B (p.time i.castSucc) ω) := by
  have hi := AugmentedItoCell.itoIntegral_cellClass hB T
    (p.time i.castSucc) (p.time i.succ) (p.left_le_right i) (p.node_mem i.succ).2 hBmeas
    (stepClass p hBmeas H hH hK hbound)
  rw [restricted_stepClass_eq_cellClass p hBmeas H hH hK hbound i] at hi
  have hd : ⇑(itoIntegralCLM_T hB T hBmeas (cellClass (μ := μ) p hBmeas H K hK i))
      =ᵐ[μ] fun ω =>
        itoProcessCLM hB T (p.time i.succ) hBmeas (stepClass p hBmeas H hH hK hbound) ω -
        itoProcessCLM hB T (p.time i.castSucc) hBmeas (stepClass p hBmeas H hH hK hbound) ω := by
    rw [hi]
    exact Lp.coeFn_sub _ _
  exact hd.symm.trans (AugmentedPastFactor.itoIntegral_stepClass hB T hBmeas
    (p.left_le_right i) (p.node_mem i.succ).2 (H (p.time i.castSucc)) K hK (hH _)
    (Eventually.of_forall (hbound _ (p.node_mem i.castSucc))))

/-- One probability-one event identifies all cell increments of the actual
continuous modification with the corresponding Brownian left products. -/
theorem continuousMod_stepClass_increments (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    ∀ᵐ ω ∂μ, ∀ i : Fin n,
      itoContinuousMod T hBmeas (stepClass p hBmeas H hH hK hbound) (p.time i.succ) ω -
      itoContinuousMod T hBmeas (stepClass p hBmeas H hH hK hbound) (p.time i.castSucc) ω =
        H (p.time i.castSucc) ω * (B (p.time i.succ) ω - B (p.time i.castSucc) ω) := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [process_increment_stepClass hB p hBmeas H hH hK hbound i,
    itoContinuousMod_modification hB T hBmeas hBcont
      (stepClass p hBmeas H hH hK hbound) (p.node_mem i.succ).2,
    itoContinuousMod_modification hB T hBmeas hBcont
      (stepClass p hBmeas H hH hK hbound) (p.node_mem i.castSucc).2] with ω hi hr hl
  rw [hr, hl]
  exact hi

/-- Exact mean-square approximation error, using the actual Itô isometry. -/
theorem mean_square_error_eq (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    (∫ ω, (brownianSum B p H ω -
      itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound) ω) ^ 2 ∂μ) =
      ∫ z, (leftStep p H z.1 z.2 - H z.1 z.2) ^ 2 ∂(timeMeasure_T T).prod μ := by
  let U := stepClass p hBmeas H hH hK hbound
  let V := coefficientClass T hBmeas H hH hleft hbound
  let I := itoIntegralCLM_T hB T hBmeas
  have hi : (∫ ω, (brownianSum B p H ω - I V ω) ^ 2 ∂μ) = ‖I U - I V‖ ^ 2 := by
    rw [lp_two_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (I U) (I V),
      itoIntegral_stepClass_ae_sum hB p hBmeas H hH hK hbound] with ω hs hu
    change (I U - I V) ω = I U ω - I V ω at hs
    rw [hs, hu]
  change (∫ ω, (brownianSum B p H ω - I V ω) ^ 2 ∂μ) = _
  rw [hi, ← map_sub, itoIntegralCLM_T_norm]
  exact stepClass_error_norm_sq p hBmeas H hH hleft hK hbound

/-- The displayed error has genuine L² membership, independently of its integral formula. -/
theorem sum_error_memLp (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    MemLp (fun ω => brownianSum B p H ω -
      itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound) ω) 2 μ :=
  (brownianSum_memLp hB p hBmeas H hH hK hbound).sub (Lp.memLp _)

section Limits

variable (hB : IsPreBrownianReal B μ) {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) (hBmeas : ∀ t, Measurable (B t))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))

include hmesh hδ hK

/-- Literal Brownian left sums converge in the actual L² space. -/
theorem tendsto_sumLp :
    Tendsto (fun k => sumLp hB (p k) hBmeas H hH hK hbound) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound))) := by
  simp_rw [sumLp_eq_itoIntegral]
  exact tendsto_itoIntegral_stepClass p hBmeas H hH hleft hK hbound hmesh hδ hB

/-- The literal real mean-square error tends to zero. No convergence assumption
on stochastic sums is used. -/
theorem mean_square_error_tendsto :
    Tendsto (fun k => ∫ ω, (brownianSum B (p k) H ω -
      itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound) ω) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  simp_rw [mean_square_error_eq hB _ hBmeas H hH hleft hK hbound]
  exact leftStep_square_error_tendsto p (augFiltration (μ := μ) hBmeas)
    H hH hleft hK hbound hmesh hδ

end Limits

/-- Concrete uniform left sums converge in L², including when the horizon is zero. -/
theorem tendsto_uniform_sumLp (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Tendsto (fun k => sumLp hB (Partition.uniform T k) hBmeas H hH hK hbound) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound))) :=
  tendsto_sumLp hB (Partition.uniform T) hBmeas H hH hleft hK hbound
    (fun k i => (Partition.uniform_cell_length T k i).le) (Partition.uniform_mesh_tendsto T)

/-- Concrete uniform left sums converge in literal mean square. -/
theorem uniform_mean_square_error_tendsto (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Tendsto (fun k => ∫ ω, (brownianSum B (Partition.uniform T k) H ω -
      itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound) ω) ^ 2 ∂μ)
      atTop (𝓝 0) :=
  mean_square_error_tendsto hB (Partition.uniform T) hBmeas H hH hleft hK hbound
    (fun k i => (Partition.uniform_cell_length T k i).le) (Partition.uniform_mesh_tendsto T)

end ItoPort.PartitionItoSum
