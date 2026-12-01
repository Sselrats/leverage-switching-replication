import ItoPort.ItoPartitionApproximation
import ItoPort.TaylorPartition
import ItoPort.TightProductLimit

/-!
# Taylor remainders along random continuous paths

The mesh is deterministic. Path continuity on a compact time interval gives
vanishing maximal state increments. Compact `C²` regularity then makes the
ratio of the actual Taylor remainder to the realized quadratic variation
vanish pathwise. A genuine uniform first-moment bound on that quadratic
variation suffices to conclude convergence in measure.

No pathwise bound on quadratic variation, measurable choice of a modulus,
independence, or stochastic change-of-variables formula is assumed.
-/

noncomputable section

namespace ItoPort.TaylorRemainderInMeasure

open MeasureTheory Filter Set
open ItoPartitionApproximation TaylorPartition
open scoped BigOperators Topology NNReal

variable {Ω : Type*}

/-- State values at all nodes of the actual deterministic partition. -/
def sample {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (i : Fin (n + 1)) : ℝ :=
  X (p.time i) ω

/-- The realized sum of squared state increments. -/
def quadraticVariation {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, increment (sample p X ω) i ^ 2

/-- The actual finite sum of second-order Taylor errors. -/
def remainderSum {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (f : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, quadraticRemainder f
    (sample p X ω i.castSucc) (sample p X ω i.succ)

theorem quadraticVariation_nonneg {T : ℝ≥0} {n : ℕ}
    (p : Partition T n) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    0 ≤ quadraticVariation p X ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_quadraticVariation [MeasurableSpace Ω] {T : ℝ≥0} {n : ℕ}
    (p : Partition T n) (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t)) :
    Measurable (quadraticVariation p X) := by
  unfold quadraticVariation
  apply Finset.measurable_sum
  intro i _
  exact ((hX _ (p.node_mem i.succ)).sub
    (hX _ (p.node_mem i.castSucc))).pow_const 2

theorem measurable_maxIncrement [MeasurableSpace Ω] {T : ℝ≥0} {n : ℕ}
    (p : Partition T n) (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t)) :
    Measurable (fun ω => maxIncrement (sample p X ω)) := by
  classical
  have hm (i : Fin n) : Measurable (fun ω => ‖increment (sample p X ω) i‖₊) :=
    ((hX _ (p.node_mem i.succ)).sub (hX _ (p.node_mem i.castSucc))).nnnorm
  have hs (s : Finset (Fin n)) :
      Measurable (fun ω => s.sup fun i => ‖increment (sample p X ω) i‖₊) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sup_empty]; exact measurable_const
    | @insert i s hi ih =>
      simpa only [Finset.sup_insert, Pi.sup_def] using (hm i).sup ih
  exact hs Finset.univ

private theorem measurable_comp_on [MeasurableSpace Ω] {g : ℝ → ℝ} {s : Set ℝ}
    (hg : ContinuousOn g s) {Y : Ω → ℝ} (hY : Measurable Y)
    (hYs : ∀ ω, Y ω ∈ s) : Measurable (fun ω => g (Y ω)) := by
  exact (continuousOn_iff_continuous_domRestrict.1 hg).measurable.comp
    (hY.subtype_mk (p := fun x => x ∈ s) (h := hYs))

private theorem continuousOn_first_deriv
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U) :
    ContinuousOn (deriv f) (Icc a b) := by
  have hcont := hf.continuousOn_iteratedDerivWithin (m := 1) (by norm_num)
    hU.uniqueDiffOn
  apply (hcont.mono hsub).congr
  intro x hx
  simpa only [iteratedDeriv_one] using
    (iteratedDerivWithin_eq_iteratedDeriv (n := 1) hU.uniqueDiffOn
      ((hf.contDiffAt (hU.mem_nhds (hsub hx))).of_le (by norm_num))
      (hsub hx)).symm

/-- Measurability uses continuity of `f`, `f'`, and `f''` only on the
state interval; their values outside the open neighborhood are unrestricted. -/
theorem measurable_remainderSum [MeasurableSpace Ω]
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n) (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t))
    (hcompact : ∀ t ∈ Icc 0 T, ∀ ω, X t ω ∈ Icc a b) :
    Measurable (remainderSum p f X) := by
  have hm (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
      (i : Fin (n + 1)) :
      Measurable (fun ω => g (sample p X ω i)) :=
    measurable_comp_on hg (hX _ (p.node_mem i)) (hcompact _ (p.node_mem i))
  unfold remainderSum
  apply Finset.measurable_sum
  intro i _
  have hi := (hX _ (p.node_mem i.succ)).sub (hX _ (p.node_mem i.castSucc))
  exact (((hm f (hf.continuousOn.mono hsub) i.succ).sub
    (hm f (hf.continuousOn.mono hsub) i.castSucc)).sub
    ((hm (deriv f) (continuousOn_first_deriv hU hf hsub) i.castSucc).mul hi)).sub
    ((measurable_const.mul
      (hm (iteratedDeriv 2 f) (continuousOn_second_deriv hU hf hsub) i.castSucc)).mul
      (hi.pow_const 2))

/-- The exact finite Taylor identity at the actual path endpoints. -/
theorem partition_identity {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (f : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    f (X T ω) - f (X 0 ω) =
      (∑ i : Fin n, deriv f (X (p.time i.castSucc) ω) *
        increment (sample p X ω) i) +
      (∑ i : Fin n, (1 / 2 : ℝ) * iteratedDeriv 2 f (X (p.time i.castSucc) ω) *
        increment (sample p X ω) i ^ 2) + remainderSum p f X ω := by
  simpa only [sample, p.first, p.last, remainderSum] using
    taylor_partition_identity f (sample p X ω)

/-- Compact time continuity and a vanishing deterministic mesh imply
vanishing actual maximum state increments. -/
theorem maxIncrement_tendsto_zero
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hcont : ContinuousOn (fun t => X t ω) (Icc 0 T))
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => (maxIncrement (sample (p k) X ω) : ℝ)) atTop (𝓝 0) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff_le.1 hu (ε / 2) (by positivity)
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with k hk
  have hb : maxIncrement (sample (p k) X ω) ≤ ⟨ε / 2, by positivity⟩ := by
    apply Finset.sup_le
    intro i _
    have ht : dist ((p k).time i.succ) ((p k).time i.castSucc) ≤ r := by
      change |((p k).time i.succ : ℝ) - (p k).time i.castSucc| ≤ r
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
        ((p k).left_le_right i)))]
      exact (hmesh k i).trans hk.le
    have hv := huc _ ((p k).node_mem i.succ) _ ((p k).node_mem i.castSucc) ht
    exact_mod_cast hv
  have hb' : (maxIncrement (sample (p k) X ω) : ℝ) ≤ ε / 2 :=
    NNReal.coe_le_coe.mpr hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
  linarith

/-- A zero sum of squared increments forces the actual Taylor remainder
sum to be zero, including empty or repeated-node partitions. -/
theorem remainderSum_eq_zero_of_quadraticVariation_eq_zero
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (f : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hq : quadraticVariation p X ω = 0) :
    remainderSum p f X ω = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun (i : Fin n) _ => sq_nonneg (increment (sample p X ω) i))).1 hq
  apply Finset.sum_eq_zero
  intro i hi
  have hi0 : increment (sample p X ω) i = 0 := sq_eq_zero_iff.mp (hz i hi)
  have hstate : sample p X ω i.succ = sample p X ω i.castSucc :=
    sub_eq_zero.mp hi0
  rw [hstate, quadraticRemainder_self]

/-- The measurable ratio needs no chosen oscillation modulus and no
pathwise boundedness of the quadratic-variation sums. -/
theorem remainderRatio_tendsto_zero
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U)
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hcompact : ∀ t ∈ Icc 0 T, X t ω ∈ Icc a b)
    (hmax : Tendsto (fun k => (maxIncrement (sample (p k) X ω) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun k => remainderSum (p k) f X ω / quadraticVariation (p k) X ω)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r, hr, hosc⟩ := exists_second_deriv_oscillation hU hf hsub hε
  filter_upwards [hmax.eventually (gt_mem_nhds hr)] with k hk
  have hb := abs_remainder_sum_le hU hf hsub (sample (p k) X ω)
    (fun i => hcompact _ ((p k).node_mem i))
    (fun i => (abs_increment_le_maxIncrement _ i).trans hk.le) hosc
  have hq := quadraticVariation_nonneg (p k) X ω
  change |remainderSum (p k) f X ω| ≤ (ε / 2) * quadraticVariation (p k) X ω at hb
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hq]
  by_cases hq0 : quadraticVariation (p k) X ω = 0
  · simp only [hq0, div_zero]
    exact hε
  · have hqpos : 0 < quadraticVariation (p k) X ω := lt_of_le_of_ne hq (Ne.symm hq0)
    exact ((div_le_iff₀ hqpos).2 hb).trans_lt (by linarith)

section Probability

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Actual Taylor remainder sums vanish in measure for continuous compact
paths when their realized quadratic variations have a uniform first moment.
The hypotheses include genuine integrability rather than a totalized integral
inequality alone. Path continuity is needed only almost everywhere. -/
theorem remainderSum_tendstoInMeasure
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U)
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t))
    (hcompact : ∀ t ∈ Icc 0 T, ∀ ω, X t ω ∈ Icc a b)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T))
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hQ : ∀ k, Integrable (quadraticVariation (p k) X) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k, (∫ ω, quadraticVariation (p k) X ω ∂μ) ≤ C) :
    TendstoInMeasure μ (fun k => remainderSum (p k) f X) atTop 0 := by
  have hratio := TightProductLimit.mul_tendstoInMeasure_of_ae_tendsto
    (fun k ω => remainderSum (p k) f X ω / quadraticVariation (p k) X ω)
    (fun k => quadraticVariation (p k) X)
    (fun k => ((measurable_remainderSum hU hf hsub (p k) X hX hcompact).div
      (measurable_quadraticVariation (p k) X hX)).aestronglyMeasurable)
    (hcont.mono fun ω hω => remainderRatio_tendsto_zero hU hf hsub p X ω
      (fun t ht => hcompact t ht ω) (maxIncrement_tendsto_zero p X ω hω hmesh hδ))
    hQ (fun k => Filter.Eventually.of_forall (quadraticVariation_nonneg (p k) X))
    hC hbound
  apply hratio.congr _ (Filter.EventuallyEq.rfl)
  intro k
  apply Filter.Eventually.of_forall
  intro ω
  dsimp only
  by_cases hq : quadraticVariation (p k) X ω = 0
  · rw [hq, div_zero, zero_mul,
      remainderSum_eq_zero_of_quadraticVariation_eq_zero (p k) f X ω hq]
  · exact div_mul_cancel₀ _ hq

/-- Uniform partitions provide all deterministic mesh hypotheses explicitly. -/
theorem uniform_remainderSum_tendstoInMeasure
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {a b : ℝ} (hsub : Icc a b ⊆ U)
    (T : ℝ≥0) (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t ∈ Icc 0 T, Measurable (X t))
    (hcompact : ∀ t ∈ Icc 0 T, ∀ ω, X t ω ∈ Icc a b)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hQ : ∀ k, Integrable (quadraticVariation (Partition.uniform T k) X) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k, (∫ ω, quadraticVariation (Partition.uniform T k) X ω ∂μ) ≤ C) :
    TendstoInMeasure μ (fun k => remainderSum (Partition.uniform T k) f X) atTop 0 :=
  remainderSum_tendstoInMeasure hU hf hsub (Partition.uniform T) X hX hcompact hcont
    (fun k i => (Partition.uniform_cell_length T k i).le)
    (Partition.uniform_mesh_tendsto T) hQ hC hbound

end Probability

end ItoPort.TaylorRemainderInMeasure
