import ItoPort.PredictableAugmentation
import ItoPort.CIRLocalSolution
import ItoPort.SolutionDifferenceEnergy
import Mathlib.Order.Interval.Set.Union

/-!
# Actual left-step approximations on deterministic finite partitions

The step process is constructed from bounded adapted values at left endpoints.
Its predictable simple-process realization is explicit. Refining deterministic
partitions and left continuity of the coefficient give square-integral convergence;
the actual raw Itô and drift operators then transfer this to L² convergence.
No stochastic change-of-variables formula is an assumption of these results.
-/

noncomputable section

namespace ItoPort.ItoPartitionApproximation

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Consecutive nodes covering a prescribed finite horizon. Repeated nodes are allowed. -/
structure Partition (T : ℝ≥0) (n : ℕ) where
  time : Fin (n + 1) → ℝ≥0
  monotone : Monotone time
  first : time 0 = 0
  last : time (Fin.last n) = T

namespace Partition

variable {T : ℝ≥0} {n : ℕ} (p : Partition T n)

theorem node_mem (i : Fin (n + 1)) : p.time i ∈ Icc 0 T := by
  refine ⟨bot_le, ?_⟩
  exact (p.monotone (Fin.le_last i)).trans_eq p.last

theorem left_le_right (i : Fin n) : p.time i.castSucc ≤ p.time i.succ :=
  p.monotone (by change i.val ≤ i.val + 1; omega)

theorem exists_cell {t : ℝ≥0} (ht : t ∈ Ioc 0 T) :
    ∃ i : Fin n, t ∈ Ioc (p.time i.castSucc) (p.time i.succ) := by
  let f : ℕ → ℝ≥0 := fun k => p.time ⟨min k n, by omega⟩
  have hf0 : f 0 = 0 := by
    exact (congrArg p.time (Fin.ext (by simp))).trans p.first
  have hfn : f n = T := by
    exact (congrArg p.time (Fin.ext (by simp))).trans p.last
  have hu := Ioc_subset_biUnion_Ioc n f (hf0 ▸ hfn ▸ ht)
  obtain ⟨i, hi, hit⟩ := mem_iUnion₂.mp hu
  have hin : i < n := Finset.mem_range.mp hi
  have hleft : f i = p.time (⟨i, hin⟩ : Fin n).castSucc :=
    congrArg p.time (Fin.ext (min_eq_left (Nat.le_of_lt hin)))
  have hright : f (i + 1) = p.time (⟨i, hin⟩ : Fin n).succ :=
    congrArg p.time (Fin.ext (min_eq_left (Nat.succ_le_of_lt hin)))
  exact ⟨⟨i, hin⟩, by rwa [← hleft, ← hright]⟩

theorem cell_unique {t : ℝ≥0} {i j : Fin n}
    (hi : t ∈ Ioc (p.time i.castSucc) (p.time i.succ))
    (hj : t ∈ Ioc (p.time j.castSucc) (p.time j.succ)) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with hij | hji
  · have hle : p.time i.succ ≤ p.time j.castSucc :=
      p.monotone (by change i.val + 1 ≤ j.val; exact hij)
    exact (not_lt_of_ge (hi.2.trans hle)) hj.1
  · have hle : p.time j.succ ≤ p.time i.castSucc :=
      p.monotone (by change j.val + 1 ≤ i.val; exact hji)
    exact (not_lt_of_ge (hj.2.trans hle)) hi.1

end Partition

/-- The literal finite left-step process, with zero outside its cells. -/
def leftStep {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (Ioc (p.time i.castSucc) (p.time i.succ)).indicator
    (fun _ => H (p.time i.castSucc) ω) t

theorem leftStep_eq_of_mem {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H : ℝ≥0 → Ω → ℝ) {t : ℝ≥0} {i : Fin n}
    (ht : t ∈ Ioc (p.time i.castSucc) (p.time i.succ)) (ω : Ω) :
    leftStep p H t ω = H (p.time i.castSucc) ω := by
  classical
  unfold leftStep
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => hji (p.cell_unique hj ht)) _
  · simp

theorem leftStep_abs_le {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H : ℝ≥0 → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) (t : ℝ≥0) (ω : Ω) :
    |leftStep p H t ω| ≤ K := by
  classical
  by_cases he : ∃ i : Fin n, t ∈ Ioc (p.time i.castSucc) (p.time i.succ)
  · obtain ⟨i, hi⟩ := he
    rw [leftStep_eq_of_mem p H hi]
    exact hH _ (p.node_mem i.castSucc) ω
  · have hz : leftStep p H t ω = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_notMem (fun hi => he ⟨i, hi⟩) _
    rw [hz, abs_zero]
    exact hK

/-- A bounded adapted random variable on one left-open, right-closed cell. -/
def cellProcess (𝓕 : Filtration ℝ≥0 mΩ) (l r : ℝ≥0) (hlr : l ≤ r)
    (Z : Ω → ℝ) (hZ : Measurable[𝓕 l] Z) {K : ℝ}
    (hbound : ∀ ω, |Z ω| ≤ K) : SimpleProcess ℝ 𝓕 where
  valueBot := 0
  value := Finsupp.single (l, r) Z
  le_of_mem_support_value := by
    intro p hp
    have hp' : p = (l, r) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    simpa only [hp'] using hlr
  measurable_valueBot := measurable_const
  measurable_value' := by
    intro p hp
    have hp' : p = (l, r) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    subst p
    simpa only [Finsupp.single_eq_same] using hZ
  bounded_valueBot := ⟨0, by simp⟩
  bounded_value := by
    refine ⟨K, ?_⟩
    intro p hp ω
    have hp' : p = (l, r) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
    subst p
    simpa only [Finsupp.single_eq_same, Real.norm_eq_abs] using hbound ω

theorem cellProcess_apply (𝓕 : Filtration ℝ≥0 mΩ) (l r : ℝ≥0) (hlr : l ≤ r)
    (Z : Ω → ℝ) (hZ : Measurable[𝓕 l] Z) {K : ℝ}
    (hbound : ∀ ω, |Z ω| ≤ K) (t : ℝ≥0) (ω : Ω) :
    cellProcess 𝓕 l r hlr Z hZ hbound t ω =
      (Ioc l r).indicator (fun _ => Z ω) t := by
  classical
  simp only [cellProcess, SimpleProcess.apply_eq, Pi.zero_apply,
    indicator_zero, zero_add]
  exact Finsupp.sum_single_index (by simp)

def leftSimple {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (𝓕 : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted 𝓕 H)
    {K : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    SimpleProcess ℝ 𝓕 :=
  ∑ i : Fin n, cellProcess 𝓕 _ _ (p.left_le_right i) _ (hH _).measurable
    (hbound _ (p.node_mem i.castSucc))

theorem leftSimple_apply {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (𝓕 : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted 𝓕 H)
    {K : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) (t : ℝ≥0) (ω : Ω) :
    leftSimple p 𝓕 H hH hbound t ω = leftStep p H t ω := by
  classical
  let V (i : Fin n) := cellProcess 𝓕 _ _ (p.left_le_right i) _
    (hH _).measurable (hbound _ (p.node_mem i.castSucc))
  have hsum (s : Finset (Fin n)) :
      (∑ i ∈ s, V i) t ω = ∑ i ∈ s, V i t ω := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp only [Finset.sum_insert hi, SimpleProcess.coe_add,
        Pi.add_apply, ih]
  simpa only [leftSimple, leftStep, V, cellProcess_apply] using hsum Finset.univ

theorem leftStep_stronglyPredictable {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (𝓕 : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted 𝓕 H)
    {K : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    IsStronglyPredictable 𝓕 (leftStep p H) := by
  have heq : (fun t ω => leftSimple p 𝓕 H hH hbound t ω) = leftStep p H :=
    funext fun t => funext fun ω => leftSimple_apply p 𝓕 H hH hbound t ω
  rw [← heq]
  exact (leftSimple p 𝓕 H hH hbound).isStronglyPredictable

/-- Every literal finite left-step path is time-integrable. -/
theorem leftStep_integrable_time {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Integrable (fun t => leftStep p H t ω) (timeMeasure_T T) := by
  classical
  exact integrable_finsetSum Finset.univ (fun i _ =>
    (integrable_const (H (p.time i.castSucc) ω)).indicator measurableSet_Ioc)

/-- The actual Lebesgue integral is exactly the finite left quadrature sum. -/
theorem integral_leftStep {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (∫ t, leftStep p H t ω ∂timeMeasure_T T) =
      ∑ i : Fin n, H (p.time i.castSucc) ω *
        ((p.time i.succ : ℝ) - p.time i.castSucc) := by
  classical
  unfold leftStep
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (H (p.time i.castSucc) ω)).indicator measurableSet_Ioc)]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : Ioc (p.time i.castSucc) (p.time i.succ) ⊆ Ioc 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt bot_le ht.1, ht.2.trans (p.node_mem i.succ).2⟩
  have hm : (timeMeasure_T T).real (Ioc (p.time i.castSucc) (p.time i.succ)) =
      (p.time i.succ : ℝ) - p.time i.castSucc := by
    rw [measureReal_def, timeMeasure_T, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hsub, timeMeasure_Ioc, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr (p.left_le_right i))
  rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, hm, mul_comm]

/-- Left continuity is enough: the selected endpoint is strictly before the
sample time, including at a stopping time retained by a left-continuous mask. -/
theorem leftStep_tendsto {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) (H : ℝ≥0 → Ω → ℝ)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)), ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) {t : ℝ≥0} (ht : t ∈ Ioc 0 T) (ω : Ω) :
    Tendsto (fun k => leftStep (p k) H t ω) atTop (𝓝 (H t ω)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hcont⟩ := Metric.continuousWithinAt_iff.mp (hleft ω t) ε hε
  filter_upwards [hδ.eventually (eventually_lt_nhds hr)] with k hk
  obtain ⟨i, hi⟩ := (p k).exists_cell ht
  rw [leftStep_eq_of_mem (p k) H hi]
  apply hcont hi.1
  change |((p k).time i.castSucc : ℝ) - (t : ℝ)| < r
  rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hi.1.le))]
  have htr : (t : ℝ) ≤ (p k).time i.succ := NNReal.coe_le_coe.mpr hi.2
  linarith [hmesh k i]

section Product

variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A bounded predictable coefficient is genuinely product-square-integrable. -/
theorem bounded_memLp {T : ℝ≥0} (𝓕 : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hp : IsStronglyPredictable 𝓕 H) {K : ℝ}
    (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    MemLp (Function.uncurry H) 2 ((timeMeasure_T T).prod μ) := by
  apply MemLp.of_bound (hp.mono 𝓕.predictable_le_prod).aestronglyMeasurable K
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  exact hbound z.1 ⟨hz.1.le, hz.2⟩ z.2

/-- Each actual finite left-step process has a product L² class. -/
theorem leftStep_memLp {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (𝓕 : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted 𝓕 H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    MemLp (Function.uncurry (leftStep p H)) 2 ((timeMeasure_T T).prod μ) :=
  bounded_memLp 𝓕 _ (leftStep_stronglyPredictable p 𝓕 H hH hbound)
    (fun t _ ω => leftStep_abs_le p H hK hbound t ω)

/-- The square error tends to zero for ordinary time × probability measure.
The domination is the explicit constant `(2*K)^2`, not an assumed L² limit. -/
theorem leftStep_square_error_tendsto {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) (𝓕 : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted 𝓕 H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)), ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, (leftStep (p k) H z.1 z.2 - H z.1 z.2) ^ 2
      ∂(timeMeasure_T T).prod μ) atTop (𝓝 0) := by
  have hp := hH.isStronglyPredictable_of_leftContinuous hleft
  have hm := (hp.mono 𝓕.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure_T T).prod μ)
  have hmn (k : ℕ) := ((leftStep_stronglyPredictable (p k) 𝓕 H hH hbound).mono
    𝓕.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure_T T).prod μ)
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hbd (k : ℕ) : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      ‖(leftStep (p k) H z.1 z.2 - H z.1 z.2) ^ 2‖ ≤ (2 * K) ^ 2 := by
    filter_upwards [ht] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb₁ := leftStep_abs_le (p k) H hK hbound z.1 z.2
    have hb₂ := hbound z.1 ⟨hz.1.le, hz.2⟩ z.2
    have hdiff : |leftStep (p k) H z.1 z.2 - H z.1 z.2| ≤ 2 * K :=
      (abs_sub _ _).trans (by linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hlim : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun k => (leftStep (p k) H z.1 z.2 - H z.1 z.2) ^ 2) atTop (𝓝 0) := by
    filter_upwards [ht] with z hz
    simpa using ((leftStep_tendsto p H hleft hmesh hδ hz z.2).sub
      (tendsto_const_nhds (x := H z.1 z.2))).pow 2
  simpa +unfoldPartialApp only [Function.uncurry_def, Pi.sub_apply, Pi.pow_apply, integral_zero] using
    tendsto_integral_of_dominated_convergence (fun _ => (2 * K) ^ 2)
    (fun k => ((hmn k).sub hm).pow 2) (integrable_const _) hbd hlim

variable {B : ℝ≥0 → Ω → ℝ}

/-- The raw predictable class of the actual bounded left-continuous coefficient. -/
def coefficientClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas
    (hH.isStronglyPredictable_of_leftContinuous hleft)
    (bounded_memLp _ H (hH.isStronglyPredictable_of_leftContinuous hleft) hbound)

/-- The actual raw class of a finite left-step approximation; augmented
predictability is removed by the established conditional-expectation construction. -/
def stepClass {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas
    (leftStep_stronglyPredictable p _ H hH hbound)
    (leftStep_memLp p _ H hH hK hbound)

theorem coefficientClass_ae_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    ⇑(coefficientClass T hBmeas H hH hleft hbound) =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry H :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas _ _

theorem stepClass_ae_eq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    ⇑(stepClass p hBmeas H hH hK hbound) =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry (leftStep p H) :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas _ _

/-- The raw-class norm computes the ordinary product square error. -/
theorem stepClass_error_norm_sq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    ‖stepClass p hBmeas H hH hK hbound -
      coefficientClass T hBmeas H hH hleft hbound‖ ^ 2 =
      ∫ z, (leftStep p H z.1 z.2 - H z.1 z.2) ^ 2 ∂(timeMeasure_T T).prod μ := by
  let U := stepClass p hBmeas H hH hK hbound
  let V := coefficientClass T hBmeas H hH hleft hbound
  have hm : StronglyMeasurable[(natFiltration hBmeas).predictable]
      (fun z => ((U - V) z) ^ 2) := (Lp.stronglyMeasurable (U - V)).pow 2
  change ‖U - V‖ ^ 2 = _
  have htrim : (∫ z, ((U - V) z) ^ 2 ∂trimMeasure_T (μ := μ) T hBmeas) =
      ∫ z, ((U - V) z) ^ 2 ∂(timeMeasure_T T).prod μ :=
    (integral_trim (natFiltration hBmeas).predictable_le_prod hm).symm
  rw [lp_two_norm_sq, htrim]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (Lp.coeFn_sub U V), stepClass_ae_eq p hBmeas H hH hK hbound,
      coefficientClass_ae_eq T hBmeas H hH hleft hbound] with z hs hu hv
  change (U - V) z = U z - V z at hs
  change U z = leftStep p H z.1 z.2 at hu
  change V z = H z.1 z.2 at hv
  rw [hs, hu, hv]

/-- Refining deterministic partitions converge in the actual raw predictable L²
space, for bounded augmented-adapted left-continuous coefficients. -/
theorem tendsto_stepClass {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) (hBmeas : ∀ t, Measurable (B t))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => stepClass (p k) hBmeas H hH hK hbound) atTop
      (𝓝 (coefficientClass T hBmeas H hH hleft hbound)) := by
  have hsq := leftStep_square_error_tendsto (μ := μ) p
    (augFiltration (μ := μ) hBmeas) H hH hleft hK hbound hmesh hδ
  have hn : Tendsto (fun k => ‖stepClass (p k) hBmeas H hH hK hbound -
      coefficientClass T hBmeas H hH hleft hbound‖ ^ 2) atTop (𝓝 0) := by
    simpa only [stepClass_error_norm_sq] using hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hn

end Product

section Operators

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))

include hmesh hδ hH hleft hK hbound

/-- Genuine terminal Lebesgue drift integrals converge in L². Both path
integrals are integrable before their subtraction is rewritten. -/
theorem drift_square_error_tendsto :
    Tendsto (fun k => ∫ ω, ((∫ s, leftStep (p k) H s ω ∂timeMeasure_T T) -
      ∫ s, H s ω ∂timeMeasure_T T) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hH₂ := bounded_memLp (μ := μ) (augFiltration (μ := μ) hBmeas) H
    (hH.isStronglyPredictable_of_leftContinuous hleft) hbound
  have hS₂ (k : ℕ) := leftStep_memLp (μ := μ) (p k)
    (augFiltration (μ := μ) hBmeas) H hH hK hbound
  have hb (k : ℕ) : (∫ ω, ((∫ s, leftStep (p k) H s ω ∂timeMeasure_T T) -
      ∫ s, H s ω ∂timeMeasure_T T) ^ 2 ∂μ) ≤
      (T : ℝ) * ∫ z, (leftStep (p k) H z.1 z.2 - H z.1 z.2) ^ 2
        ∂(timeMeasure_T T).prod μ := by
    have heq : (fun ω => (∫ s, leftStep (p k) H s ω ∂timeMeasure_T T) -
        ∫ s, H s ω ∂timeMeasure_T T) =ᵐ[μ]
        fun ω => ∫ s, leftStep (p k) H s ω - H s ω ∂timeMeasure_T T := by
      filter_upwards [((hS₂ k).integrable (by norm_num)).prod_left_ae,
        (hH₂.integrable (by norm_num)).prod_left_ae] with ω hs hh
      exact (integral_sub hs hh).symm
    have hieq : (∫ ω, ((∫ s, leftStep (p k) H s ω ∂timeMeasure_T T) -
        ∫ s, H s ω ∂timeMeasure_T T) ^ 2 ∂μ) =
        ∫ ω, (∫ s, leftStep (p k) H s ω - H s ω ∂timeMeasure_T T) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq] with ω hω
      exact congrArg (fun x : ℝ => x ^ 2) hω
    rw [hieq]
    simpa +unfoldPartialApp only [Function.uncurry_def, Pi.sub_apply] using
      (SolutionDifferenceEnergy.drift_integral_moments T ((hS₂ k).sub hH₂)).2
  apply squeeze_zero (fun k => integral_nonneg (fun _ => sq_nonneg _)) hb
  simpa only [mul_zero] using
    (leftStep_square_error_tendsto (μ := μ) p (augFiltration (μ := μ) hBmeas)
      H hH hleft hK hbound hmesh hδ).const_mul (T : ℝ)

/-- Terminal stochastic integrals of the actual left-step classes converge in L². -/
theorem tendsto_itoIntegral_stepClass (hB : IsPreBrownianReal B μ) :
    Tendsto (fun k => itoIntegralCLM_T hB T hBmeas
      (stepClass (p k) hBmeas H hH hK hbound)) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound))) :=
  ((itoIntegralCLM_T hB T hBmeas).continuous.tendsto _).comp
    (tendsto_stepClass p hBmeas H hH hleft hK hbound hmesh hδ)

/-- The actual assembled drift processes converge in predictable product L². -/
theorem tendsto_driftProcess_stepClass :
    Tendsto (fun k => driftProcessAssembled T hBmeas
      (stepClass (p k) hBmeas H hH hK hbound)) atTop
      (𝓝 (driftProcessAssembled T hBmeas (coefficientClass T hBmeas H hH hleft hbound))) :=
  ((driftProcessAssembled T hBmeas).continuous.tendsto _).comp
    (tendsto_stepClass p hBmeas H hH hleft hK hbound hmesh hδ)

end Operators

namespace Partition

/-- A concrete uniform partition with `k+1` cells. It is valid also at `T=0`. -/
def uniform (T : ℝ≥0) (k : ℕ) : Partition T (k + 1) where
  time i := (i.val : ℝ≥0) * T / (k + 1 : ℝ≥0)
  monotone := by
    intro i j hij
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)) (by positivity)
  first := by simp
  last := by
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_left₀ T (by positivity)

@[simp] theorem uniform_time (T : ℝ≥0) (k : ℕ) (i : Fin (k + 1 + 1)) :
    ((uniform T k).time i : ℝ) = (i.val : ℝ) * T / (k + 1 : ℝ) := by
  simp only [uniform, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_add, NNReal.coe_one]

theorem uniform_cell_length (T : ℝ≥0) (k : ℕ) (i : Fin (k + 1)) :
    ((uniform T k).time i.succ : ℝ) - (uniform T k).time i.castSucc =
      (T : ℝ) / (k + 1 : ℝ) := by
  rw [uniform_time, uniform_time]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem uniform_mesh_tendsto (T : ℝ≥0) :
    Tendsto (fun k : ℕ => (T : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using
    (tendsto_const_nhds (x := (T : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat

end Partition

section Uniform

variable {μ : Measure Ω} [IsFiniteMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- No mesh or approximation-existence hypothesis remains for this concrete sequence. -/
theorem tendsto_uniform_stepClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K) :
    Tendsto (fun k => stepClass (Partition.uniform T k) hBmeas H hH hK hbound) atTop
      (𝓝 (coefficientClass T hBmeas H hH hleft hbound)) :=
  tendsto_stepClass (Partition.uniform T) hBmeas H hH hleft hK hbound
    (fun k i => (Partition.uniform_cell_length T k i).le) (Partition.uniform_mesh_tendsto T)

variable [IsProbabilityMeasure μ]

/-- Terminal Itô L² convergence along the concrete uniform partitions. -/
theorem tendsto_itoIntegral_uniform_stepClass (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hB : IsPreBrownianReal B μ) :
    Tendsto (fun k => itoIntegralCLM_T hB T hBmeas
      (stepClass (Partition.uniform T k) hBmeas H hH hK hbound)) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas (coefficientClass T hBmeas H hH hleft hbound))) :=
  tendsto_itoIntegral_stepClass (Partition.uniform T) hBmeas H hH hleft hK hbound
    (fun k i => (Partition.uniform_cell_length T k i).le) (Partition.uniform_mesh_tendsto T) hB

end Uniform

end ItoPort.ItoPartitionApproximation
