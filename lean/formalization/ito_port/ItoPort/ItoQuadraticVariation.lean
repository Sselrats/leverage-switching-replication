import ItoPort.ItoPartitionEnergy
import ItoPort.AugmentedQuadraticVariation
import ItoPort.TightProductLimit

/-!
# Weighted quadratic variation of the actual bounded-coefficient Itô process

The local Itô approximation error is controlled by its genuine expected sum
of squares. Finite Cauchy--Schwarz and bounded increment energy control the
difference of quadratic variations. Augmented Brownian weighted quadratic
variation and the proved drift quadrature approximation then identify the
limit. No pathwise quadratic-variation bound or Itô formula is assumed.
-/

noncomputable section

namespace ItoPort.ItoQuadraticVariation

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section MeasureLimits

variable [IsFiniteMeasure μ]

/-- A vanishing genuine first moment of nonnegative variables gives convergence
in measure, by Markov's inequality. -/
theorem tendstoInMeasure_zero_of_integral {ι : Type*} {l : Filter ι}
    (Q : ι → Ω → ℝ) (hQ : ∀ k, Integrable (Q k) μ)
    (hnonneg : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ Q k ω)
    (hlim : Tendsto (fun k => ∫ ω, Q k ω ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ Q l 0 := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  have hb (k : ι) : μ.real {ω | ε ≤ |Q k ω|} ≤ (∫ ω, Q k ω ∂μ) / ε := by
    have heq : {ω | ε ≤ |Q k ω|} =ᵐ[μ] {ω | ε ≤ Q k ω} := by
      filter_upwards [hnonneg k] with ω hω
      simp only [abs_of_nonneg hω]
    rw [measureReal_def, measure_congr heq]
    exact TightProductLimit.measureReal_ge_le_integral_div (hQ k) (hnonneg k) hε
  apply squeeze_zero (fun _ => measureReal_nonneg) hb
  simpa only [zero_div] using hlim.div_const ε

/-- Vanishing genuine second moments give convergence to zero in measure. -/
theorem tendstoInMeasure_zero_of_square_integral {ι : Type*} {l : Filter ι}
    (R : ι → Ω → ℝ) (hR : ∀ k, Integrable (fun ω => R k ω ^ 2) μ)
    (hlim : Tendsto (fun k => ∫ ω, R k ω ^ 2 ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ R l 0 := by
  apply TightProductLimit.tendstoInMeasure_zero_of_sq_le_abs R (fun k ω => R k ω ^ 2)
    (tendstoInMeasure_zero_of_integral _ hR
      (fun k => Eventually.of_forall fun ω => sq_nonneg _) hlim)
  intro k
  exact Eventually.of_forall fun ω => le_abs_self _

/-- Addition of two vanishing real errors, without any independence premise. -/
theorem add_tendstoInMeasure_zero {ι : Type*} {l : Filter ι}
    {A D : ι → Ω → ℝ} (hA : TendstoInMeasure μ A l 0)
    (hD : TendstoInMeasure μ D l 0) :
    TendstoInMeasure μ (fun k ω => A k ω + D k ω) l 0 := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  have hlimA := (tendstoInMeasure_iff_measureReal_norm.mp hA) (ε / 2) (half_pos hε)
  have hlimD := (tendstoInMeasure_iff_measureReal_norm.mp hD) (ε / 2) (half_pos hε)
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hlimA hlimD
  apply squeeze_zero (fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using hlimA.add hlimD)
  intro k
  calc
    _ ≤ μ.real ({ω | ε / 2 ≤ |A k ω|} ∪ {ω | ε / 2 ≤ |D k ω|}) := by
      apply measureReal_mono (h₂ := measure_ne_top μ _)
      intro ω hω
      change ε ≤ |A k ω + D k ω| at hω
      by_cases ha : ε / 2 ≤ |A k ω|
      · exact Or.inl ha
      right
      have hd := abs_add_le (A k ω) (D k ω)
      change ε / 2 ≤ |D k ω|
      linarith
    _ ≤ _ := measureReal_union_le _ _

/-- A limit is equivalently the zero limit of the literal difference. -/
theorem tendstoInMeasure_of_sub_zero {ι : Type*} {l : Filter ι}
    (X : ι → Ω → ℝ) (Y : Ω → ℝ)
    (h : TendstoInMeasure μ (fun k ω => X k ω - Y ω) l 0) :
    TendstoInMeasure μ X l Y := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h ⊢
  simpa only [Pi.zero_apply, sub_zero] using h

end MeasureLimits

/-- A literal state increment on one cell. -/
def increment {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (X : ℝ≥0 → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  X (p.time i.succ) ω - X (p.time i.castSucc) ω

/-- The actual weighted quadratic-variation sum. -/
def weightedQV {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (W X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, W (p.time i.castSucc) ω * increment p X i ω ^ 2

/-- The same sum with the diffusion coefficient frozen at each left endpoint. -/
def frozenQV (B : ℝ≥0 → Ω → ℝ) {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (W σ : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, W (p.time i.castSucc) ω *
    (σ (p.time i.castSucc) ω * increment p B i ω) ^ 2

section ActualEnergy

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The sum of squared sums of two actual Itô increments has an explicit,
genuine first-moment bound independent of the number of cells. -/
theorem sum_add_increment_energy_le (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Integrable (fun ω => ∑ i : Fin n,
      (increment p (itoContinuousMod T hBmeas φ) i ω +
        increment p (itoContinuousMod T hBmeas ψ) i ω) ^ 2) μ ∧
    (∫ ω, ∑ i : Fin n,
      (increment p (itoContinuousMod T hBmeas φ) i ω +
        increment p (itoContinuousMod T hBmeas ψ) i ω) ^ 2 ∂μ) ≤
      2 * ‖φ‖ ^ 2 + 2 * ‖ψ‖ ^ 2 := by
  have hiφ (i : Fin n) := ItoPartitionEnergy.continuous_increment_memLp_two
    hB T hBmeas hBcont φ (p.node_mem i.castSucc).2 (p.node_mem i.succ).2
  have hiψ (i : Fin n) := ItoPartitionEnergy.continuous_increment_memLp_two
    hB T hBmeas hBcont ψ (p.node_mem i.castSucc).2 (p.node_mem i.succ).2
  have hi : Integrable (fun ω => ∑ i : Fin n,
      (increment p (itoContinuousMod T hBmeas φ) i ω +
        increment p (itoContinuousMod T hBmeas ψ) i ω) ^ 2) μ :=
    integrable_finsetSum _ (fun i _ => ((hiφ i).add (hiψ i)).integrable_sq)
  refine ⟨hi, ?_⟩
  have hφ := ItoPartitionEnergy.sum_increment_sq_integrable hB p hBmeas hBcont φ
  have hψ := ItoPartitionEnergy.sum_increment_sq_integrable hB p hBmeas hBcont ψ
  calc
    _ ≤ ∫ ω, 2 * (∑ i : Fin n, increment p (itoContinuousMod T hBmeas φ) i ω ^ 2) +
        2 * (∑ i : Fin n, increment p (itoContinuousMod T hBmeas ψ) i ω ^ 2) ∂μ := by
      apply integral_mono hi ((hφ.const_mul 2).add (hψ.const_mul 2))
      intro ω
      change (∑ i : Fin n, (increment p (itoContinuousMod T hBmeas φ) i ω +
        increment p (itoContinuousMod T hBmeas ψ) i ω) ^ 2) ≤
        2 * (∑ i : Fin n, increment p (itoContinuousMod T hBmeas φ) i ω ^ 2) +
        2 * (∑ i : Fin n, increment p (itoContinuousMod T hBmeas ψ) i ω ^ 2)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (increment p (itoContinuousMod T hBmeas φ) i ω -
        increment p (itoContinuousMod T hBmeas ψ) i ω)]
    _ = _ := by
      unfold increment
      rw [integral_add (hφ.const_mul 2) (hψ.const_mul 2), integral_const_mul, integral_const_mul]
      simp only [ItoPartitionEnergy.integral_sum_increment_sq hB p hBmeas hBcont]

/-- Actual L² integrand approximation controls weighted quadratic variations.
The first-moment bound and the vanishing local error are derived from the actual
Itô process, rather than assumed for a realized quadratic variation. -/
theorem weightedQV_difference_tendsto (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (ψ : ℕ → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hψ : Tendsto ψ atTop (𝓝 φ)) {C : ℝ} (hC : 0 ≤ C)
    (hψbound : ∀ k, ‖ψ k‖ ^ 2 ≤ C) (W : ℝ≥0 → Ω → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hW : ∀ k, ∀ᵐ ω ∂μ, ∀ i : Fin (m k), |W ((p k).time i.castSucc) ω| ≤ L) :
    TendstoInMeasure μ (fun k ω =>
      weightedQV (p k) W (itoContinuousMod T hBmeas φ) ω -
        weightedQV (p k) W (itoContinuousMod T hBmeas (ψ k)) ω) atTop 0 := by
  let d (k : ℕ) (i : Fin (m k)) (ω : Ω) :=
    increment (p k) (itoContinuousMod T hBmeas φ) i ω -
      increment (p k) (itoContinuousMod T hBmeas (ψ k)) i ω
  let z (k : ℕ) (i : Fin (m k)) (ω : Ω) :=
    increment (p k) (itoContinuousMod T hBmeas φ) i ω +
      increment (p k) (itoContinuousMod T hBmeas (ψ k)) i ω
  have hdint (k : ℕ) : Integrable (fun ω => ∑ i : Fin (m k), d k i ω ^ 2) μ := by
    apply integrable_finsetSum
    intro i _
    exact ((ItoPartitionEnergy.continuous_increment_memLp_two hB T hBmeas hBcont φ
      ((p k).node_mem i.castSucc).2 ((p k).node_mem i.succ).2).sub
      (ItoPartitionEnergy.continuous_increment_memLp_two hB T hBmeas hBcont (ψ k)
      ((p k).node_mem i.castSucc).2 ((p k).node_mem i.succ).2)).integrable_sq
  have hd : TendstoInMeasure μ (fun k ω => ∑ i : Fin (m k), d k i ω ^ 2) atTop 0 :=
    tendstoInMeasure_zero_of_integral _ hdint
      (fun _ => Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (ItoPartitionEnergy.difference_increment_energy_tendsto hB p hBmeas hBcont φ ψ hψ)
  have hzint (k : ℕ) : Integrable (fun ω => ∑ i : Fin (m k), z k i ω ^ 2) μ :=
    (sum_add_increment_energy_le hB (p k) hBmeas hBcont φ (ψ k)).1
  have hzbound (k : ℕ) : (∫ ω, ∑ i : Fin (m k), z k i ω ^ 2 ∂μ) ≤
      2 * ‖φ‖ ^ 2 + 2 * C :=
    (sum_add_increment_energy_le hB (p k) hBmeas hBcont φ (ψ k)).2.trans
      (by linarith [hψbound k])
  have hc := TightProductLimit.weighted_cross_tendstoInMeasure_of_integral_bound
    m (fun k i ω => W ((p k).time i.castSucc) ω) d z hL
    (by positivity : 0 ≤ 2 * ‖φ‖ ^ 2 + 2 * C) hW hd hzint hzbound
  apply hc.congr_left
  intro k
  exact Eventually.of_forall fun ω => by
    simp only [weightedQV, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d, z]
    ring

/-- The concrete uniform grid has maximum mesh tending to zero. -/
theorem uniform_maxMesh_tendsto (T : ℝ≥0) :
    Tendsto (fun k => (DriftQuadraticVariation.mesh (Partition.uniform T k).time : ℝ))
      atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => NNReal.coe_nonneg _) _ (Partition.uniform_mesh_tendsto T)
  intro k
  have hb : DriftQuadraticVariation.mesh (Partition.uniform T k).time ≤
      T / (k + 1 : ℝ≥0) := by
    unfold DriftQuadraticVariation.mesh TaylorPartition.maxIncrement
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    change |((Partition.uniform T k).time i.succ : ℝ) -
      (Partition.uniform T k).time i.castSucc| ≤ (T : ℝ) / (k + 1 : ℝ≥0)
    rw [Partition.uniform_cell_length, abs_of_nonneg (by positivity)]
    simp
  exact_mod_cast hb

/-- The actual quadratic variation differs from its literal frozen Brownian
sum by a quantity converging to zero in measure. -/
theorem actual_frozen_uniform_tendsto (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (σ : ℝ≥0 → Ω → ℝ) (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hσleft : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {K : ℝ} (hK : 0 ≤ K) (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ K)
    (W : ℝ≥0 → Ω → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hWbound : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω| ≤ L) :
    TendstoInMeasure μ (fun k ω => weightedQV (Partition.uniform T k) W
      (itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound)) ω -
        frozenQV B (Partition.uniform T k) W σ ω) atTop 0 := by
  have hb (k : ℕ) : ‖stepClass (Partition.uniform T k) hBmeas σ hσ hK hσbound‖ ^ 2 ≤
      K ^ 2 * T := by
    apply ItoPartitionEnergy.raw_norm_sq_le_of_bound T hBmeas _ hK
    filter_upwards [stepClass_ae_eq (Partition.uniform T k) hBmeas σ hσ hK hσbound] with z hz
    rw [hz]
    exact leftStep_abs_le _ σ hK hσbound z.1 z.2
  have h := weightedQV_difference_tendsto hB (Partition.uniform T) hBmeas hBcont
    (coefficientClass T hBmeas σ hσ hσleft hσbound)
    (fun k => stepClass (Partition.uniform T k) hBmeas σ hσ hK hσbound)
    (tendsto_uniform_stepClass T hBmeas σ hσ hσleft hK hσbound)
    (by positivity : 0 ≤ K ^ 2 * T) hb W hL
    (fun k => Eventually.of_forall fun ω i => hWbound _ ((Partition.uniform T k).node_mem _) ω)
  apply h.congr_left
  intro k
  filter_upwards [PartitionItoSum.continuousMod_stepClass_increments hB
    (Partition.uniform T k) hBmeas hBcont σ hσ hK hσbound] with ω hω
  congr 1
  unfold weightedQV frozenQV increment
  apply Finset.sum_congr rfl
  intro i _
  rw [hω i]

/-- The centered Brownian contribution vanishes for bounded augmented-adapted
weights on the concrete uniform partitions. -/
theorem centered_uniform_tendsto (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : ℝ≥0 → Ω → ℝ) (hZ : StronglyAdapted (augFiltration (μ := μ) hBmeas) Z)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |Z t ω| ≤ K) :
    TendstoInMeasure μ (fun k => WeightedQuadraticVariation.errorSum B
      (Partition.uniform T k).time (fun i ω => Z ((Partition.uniform T k).time i.castSucc) ω))
      atTop 0 := by
  have had (k : ℕ) (i : Fin (k + 1)) := hZ ((Partition.uniform T k).time i.castSucc)
  have hb (k : ℕ) (i : Fin (k + 1)) : ∀ᵐ ω ∂μ,
      |Z ((Partition.uniform T k).time i.castSucc) ω| ≤ K :=
    Eventually.of_forall fun ω => hbound _ ((Partition.uniform T k).node_mem _) ω
  apply tendstoInMeasure_zero_of_square_integral
  · intro k
    exact (AugmentedQuadraticVariation.moments hB hBmeas
      (Partition.uniform T k).time (Partition.uniform T k).monotone
      (fun i ω => Z ((Partition.uniform T k).time i.castSucc) ω) hK (had k) (hb k)).1.integrable_sq
  · exact AugmentedQuadraticVariation.second_moment_tendsto_zero hB hBmeas
      (fun k => k + 1) (fun k => (Partition.uniform T k).time)
      (fun k => (Partition.uniform T k).monotone)
      (fun k => (Partition.uniform T k).last.le)
      (fun k i ω => Z ((Partition.uniform T k).time i.castSucc) ω) hK had hb
      (uniform_maxMesh_tendsto T)

/-- Genuine left quadrature integrals converge in measure. -/
theorem drift_uniform_tendsto (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (Z : ℝ≥0 → Ω → ℝ) (hZ : StronglyAdapted (augFiltration (μ := μ) hBmeas) Z)
    (hleft : ∀ ω, IsLeftContinuous (fun t => Z t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |Z t ω| ≤ K) :
    TendstoInMeasure μ (fun k ω =>
      (∫ s, leftStep (Partition.uniform T k) Z s ω ∂timeMeasure_T T) -
        ∫ s, Z s ω ∂timeMeasure_T T) atTop 0 := by
  apply tendstoInMeasure_zero_of_square_integral
  · intro k
    have hi := (SolutionDifferenceEnergy.drift_integral_moments T
      (bounded_memLp (μ := μ) _ Z (hZ.isStronglyPredictable_of_leftContinuous hleft) hbound)).1
    have his := (SolutionDifferenceEnergy.drift_integral_moments T
      (leftStep_memLp (μ := μ) (Partition.uniform T k) _ Z hZ hK hbound)).1
    exact (his.sub hi).integrable_sq
  · exact drift_square_error_tendsto (Partition.uniform T) hBmeas Z hZ hleft hK hbound
      (fun k i => (Partition.uniform_cell_length T k i).le) (Partition.uniform_mesh_tendsto T)

/-- Weighted quadratic variation of the actual Itô integral converges in
measure to its actual time integral. Left continuity permits stopped
coefficients and bounded left-continuous weights. No convergence, realized
energy bound, or stochastic change-of-variables formula is an input. -/
theorem weightedQV_uniform_tendsto (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (σ : ℝ≥0 → Ω → ℝ) (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hσleft : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {K : ℝ} (hK : 0 ≤ K) (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ K)
    (W : ℝ≥0 → Ω → ℝ) (hW : StronglyAdapted (augFiltration (μ := μ) hBmeas) W)
    (hWleft : ∀ ω, IsLeftContinuous (fun t => W t ω))
    {L : ℝ} (hL : 0 ≤ L) (hWbound : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω| ≤ L) :
    TendstoInMeasure μ (fun k => weightedQV (Partition.uniform T k) W
      (itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound))) atTop
      (fun ω => ∫ s, W s ω * σ s ω ^ 2 ∂timeMeasure_T T) := by
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => W t ω * σ t ω ^ 2
  have hZ : StronglyAdapted (augFiltration (μ := μ) hBmeas) Z :=
    fun t => (hW t).mul ((hσ t).pow 2)
  have hZleft (ω : Ω) : IsLeftContinuous (fun t => Z t ω) :=
    fun t => (hWleft ω t).mul ((hσleft ω t).pow 2)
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
  have hdrift := drift_uniform_tendsto T hBmeas Z hZ hZleft hLK hZbound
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
    dsimp [Z]
    ring

end ActualEnergy

end ItoPort.ItoQuadraticVariation
