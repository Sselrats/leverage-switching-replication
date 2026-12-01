import ItoPort.ItoPartitionApproximation
import ItoPort.AugmentedItoCell
import ItoPort.DriftQuadraticVariation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Left factors multiplying general Itô increments

The volatility is kept fixed while the bounded left-continuous adapted factor
is approximated by its left steps. A finite sum of actual weighted cell classes
represents the product coefficient, and actual Itô linearity identifies its
integral with the weighted increments of the original continuous Itô process.
The volatility only needs augmented predictability and a uniform bound.
-/

noncomputable section

namespace ItoPort.ItoProductApproximation

open MeasureTheory ProbabilityTheory Filter Set Topology
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation
open scoped NNReal ENNReal BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The actual raw class of a bounded augmented-predictable coefficient. -/
def boundedClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (σ : ℝ≥0 → Ω → ℝ) (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {C : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas hσ (bounded_memLp _ σ hσ hbound)

theorem boundedClass_ae_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (σ : ℝ≥0 → Ω → ℝ) (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {C : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    ⇑(boundedClass T hBmeas σ hσ hbound) =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry σ :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas _ _

/-- Products of bounded predictable coefficients have genuine product L². -/
theorem product_memLp (T : ℝ≥0) (𝓕 : Filtration ℝ≥0 mΩ)
    (H σ : ℝ≥0 → Ω → ℝ) (hH : IsStronglyPredictable 𝓕 H)
    (hσ : IsStronglyPredictable 𝓕 σ) {K C : ℝ} (hK : 0 ≤ K)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    MemLp (fun z : ℝ≥0 × Ω => H z.1 z.2 * σ z.1 z.2) 2
      ((timeMeasure_T T).prod μ) := by
  apply bounded_memLp 𝓕 (fun t ω => H t ω * σ t ω) (hH.mul hσ)
  intro t ht ω
  rw [abs_mul]
  exact mul_le_mul (hHbound t ht ω) (hσbound t ht ω) (abs_nonneg _) hK

/-- The actual target raw class for the coefficient `H * σ`. -/
def productClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H σ : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) H)
    (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas (hH.mul hσ)
    (product_memLp T _ H σ hH hσ hK hHbound hσbound)

theorem productClass_ae_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H σ : ℝ≥0 → Ω → ℝ)
    (hH : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) H)
    (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    ⇑(productClass T hBmeas H σ hH hσ hK hHbound hσbound) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => H z.1 z.2 * σ z.1 z.2 :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas _ _

/-- When both factors are left continuous, the target is the existing
coefficient class of their literal product. -/
theorem productClass_eq_coefficientClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (H σ : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hHl : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hσl : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {K C : ℝ} (hK : 0 ≤ K)
    (hHb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσb : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hHl)
        (hσ.isStronglyPredictable_of_leftContinuous hσl) hK hHb hσb =
      coefficientClass T hBmeas (fun t ω => H t ω * σ t ω)
        (fun t => (hH t).mul (hσ t)) (fun ω t => (hHl ω t).mul (hσl ω t))
        (fun t ht ω => by
          rw [abs_mul]
          exact mul_le_mul (hHb t ht ω) (hσb t ht ω) (abs_nonneg _) hK) := rfl

/-- A finite sum of actual weighted cells of an arbitrary raw integrand. -/
def productStepClass {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  ∑ i : Fin n, AugmentedItoCell.weightedClass T (p.time i.castSucc) (p.time i.succ)
    hBmeas φ (H (p.time i.castSucc)) K hK

theorem productStepClass_ae_eq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(productStepClass p hBmeas H K hK φ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => leftStep p H z.1 z.2 * φ z := by
  classical
  have hcells : ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ i : Fin n,
      AugmentedItoCell.weightedClass T (p.time i.castSucc) (p.time i.succ)
          hBmeas φ (H (p.time i.castSucc)) K hK z =
        (Ioc (p.time i.castSucc) (p.time i.succ)).indicator
          (fun _ => H (p.time i.castSucc) z.2 * φ z) z.1 :=
    ae_all_iff.mpr fun i => AugmentedItoCell.weightedClass_ae_eq_product T
      _ _ (p.left_le_right i) hBmeas φ (H (p.time i.castSucc)) K hK (hH _)
      (Eventually.of_forall (hbound _ (p.node_mem i.castSucc)))
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n =>
      AugmentedItoCell.weightedClass T (p.time i.castSucc) (p.time i.succ)
        hBmeas φ (H (p.time i.castSucc)) K hK)), hcells] with z hs hc
  change (∑ i : Fin n, AugmentedItoCell.weightedClass T _ _ hBmeas φ
    (H (p.time i.castSucc)) K hK) z = _
  rw [hs, leftStep, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i]
  by_cases hz : z.1 ∈ Ioc (p.time i.castSucc) (p.time i.succ) <;> simp [hz]

theorem productStepClass_bounded_ae_eq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H σ : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    ⇑(productStepClass p hBmeas H K hK (boundedClass T hBmeas σ hσ hσbound))
      =ᵐ[(timeMeasure_T T).prod μ] fun z => leftStep p H z.1 z.2 * σ z.1 z.2 := by
  filter_upwards [productStepClass_ae_eq p hBmeas H hH hK hHbound
    (boundedClass T hBmeas σ hσ hσbound), boundedClass_ae_eq T hBmeas σ hσ hσbound]
    with z hu hσz
  rw [hu, hσz]
  rfl

/-- The literal left-factor sum of increments of a continuous process. -/
def incrementSum {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H M : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, H (p.time i.castSucc) ω * (M (p.time i.succ) ω - M (p.time i.castSucc) ω)

/-- Actual Itô linearity and bounded past locality give the finite-sum identity. -/
theorem itoIntegral_productStepClass (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(itoIntegralCLM_T hB T hBmeas (productStepClass p hBmeas H K hK φ)) =ᵐ[μ]
      incrementSum p H (itoContinuousMod T hBmeas φ) := by
  classical
  rw [productStepClass, map_sum]
  have hcells : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      itoIntegralCLM_T hB T hBmeas
        (AugmentedItoCell.weightedClass T (p.time i.castSucc) (p.time i.succ)
          hBmeas φ (H (p.time i.castSucc)) K hK) ω =
        H (p.time i.castSucc) ω *
          (itoContinuousMod T hBmeas φ (p.time i.succ) ω -
            itoContinuousMod T hBmeas φ (p.time i.castSucc) ω) :=
    ae_all_iff.mpr fun i => AugmentedItoCell.itoIntegral_weightedClass_continuousMod
      hB T _ _ (p.left_le_right i) (p.node_mem i.succ).2 hBmeas hBcont φ
      (H (p.time i.castSucc)) K hK (hH _)
      (Eventually.of_forall (hbound _ (p.node_mem i.castSucc)))
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin n =>
    itoIntegralCLM_T hB T hBmeas
      (AugmentedItoCell.weightedClass T (p.time i.castSucc) (p.time i.succ)
        hBmeas φ (H (p.time i.castSucc)) K hK)), hcells] with ω hs hc
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ => hc i)

theorem incrementSum_memLp (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (incrementSum p H (itoContinuousMod T hBmeas φ)) 2 μ :=
  (Lp.memLp _).ae_eq (itoIntegral_productStepClass hB p hBmeas hBcont H hH hK hbound φ)

/-- The genuine L² random variable of the literal weighted increment sum. -/
def incrementSumLp (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) : Lp ℝ 2 μ :=
  (incrementSum_memLp hB p hBmeas hBcont H hH hK hbound φ).toLp
    (incrementSum p H (itoContinuousMod T hBmeas φ))

theorem incrementSumLp_eq_itoIntegral (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    incrementSumLp hB p hBmeas hBcont H hH hK hbound φ =
      itoIntegralCLM_T hB T hBmeas (productStepClass p hBmeas H K hK φ) := by
  apply Lp.ext
  exact (incrementSum_memLp hB p hBmeas hBcont H hH hK hbound φ).coeFn_toLp.trans
    (itoIntegral_productStepClass hB p hBmeas hBcont H hH hK hbound φ).symm

/-- Freezing the volatility costs at most its squared bound in the product error. -/
theorem product_square_error_le {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (𝓕 : Filtration ℝ≥0 mΩ) (H σ : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted 𝓕 H) (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hσ : IsStronglyPredictable 𝓕 σ) {K C : ℝ} (hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    (∫ z, (leftStep p H z.1 z.2 * σ z.1 z.2 - H z.1 z.2 * σ z.1 z.2) ^ 2
      ∂(timeMeasure_T T).prod μ) ≤
      C ^ 2 * ∫ z, (leftStep p H z.1 z.2 - H z.1 z.2) ^ 2
        ∂(timeMeasure_T T).prod μ := by
  have hpH := hH.isStronglyPredictable_of_leftContinuous hleft
  have hU := product_memLp (μ := μ) T 𝓕 (leftStep p H) σ
    (leftStep_stronglyPredictable p 𝓕 H hH hHbound) hσ hK
    (fun t _ ω => leftStep_abs_le p H hK hHbound t ω) hσbound
  have hV := product_memLp (μ := μ) T 𝓕 H σ hpH hσ hK hHbound hσbound
  have hE := (leftStep_memLp (μ := μ) p 𝓕 H hH hK hHbound).sub
    (bounded_memLp (μ := μ) 𝓕 H hpH hHbound)
  rw [← integral_const_mul]
  apply integral_mono_ae (hU.sub hV).integrable_sq (hE.integrable_sq.const_mul (C ^ 2))
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  have hsq : (σ z.1 z.2) ^ 2 ≤ C ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (hσbound z.1 ⟨hz.1.le, hz.2⟩ z.2) 2
  change (leftStep p H z.1 z.2 * σ z.1 z.2 - H z.1 z.2 * σ z.1 z.2) ^ 2 ≤ _
  rw [← sub_mul, mul_pow]
  simpa only [mul_comm, Function.uncurry_def, Pi.sub_apply] using
    mul_le_mul_of_nonneg_left hsq (sq_nonneg (leftStep p H z.1 z.2 - H z.1 z.2))

theorem product_square_error_tendsto {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) (𝓕 : Filtration ℝ≥0 mΩ)
    (H σ : ℝ≥0 → Ω → ℝ) (hH : StronglyAdapted 𝓕 H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hσ : IsStronglyPredictable 𝓕 σ) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)), ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z,
      (leftStep (p k) H z.1 z.2 * σ z.1 z.2 - H z.1 z.2 * σ z.1 z.2) ^ 2
      ∂(timeMeasure_T T).prod μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun k => product_square_error_le (p k) 𝓕 H σ hH hleft hσ hK hC hHbound hσbound)
  simpa only [mul_zero] using
    (leftStep_square_error_tendsto (μ := μ) p 𝓕 H hH hleft hK hHbound hmesh hδ).const_mul
      (C ^ 2)

/-- The actual raw-class error is exactly the ordinary product square error. -/
theorem productStepClass_error_norm_sq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (H σ : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    ‖productStepClass p hBmeas H K hK (boundedClass T hBmeas σ hσ hσbound) -
      productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
        hσ hK hHbound hσbound‖ ^ 2 =
      ∫ z, (leftStep p H z.1 z.2 * σ z.1 z.2 - H z.1 z.2 * σ z.1 z.2) ^ 2
        ∂(timeMeasure_T T).prod μ := by
  let U := productStepClass p hBmeas H K hK (boundedClass T hBmeas σ hσ hσbound)
  let V := productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
    hσ hK hHbound hσbound
  have hm : StronglyMeasurable[(natFiltration hBmeas).predictable]
      (fun z => ((U - V) z) ^ 2) := (Lp.stronglyMeasurable (U - V)).pow 2
  change ‖U - V‖ ^ 2 = _
  have htrim : (∫ z, ((U - V) z) ^ 2 ∂trimMeasure_T (μ := μ) T hBmeas) =
      ∫ z, ((U - V) z) ^ 2 ∂(timeMeasure_T T).prod μ :=
    (integral_trim (natFiltration hBmeas).predictable_le_prod hm).symm
  rw [lp_two_norm_sq, htrim]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod (Lp.coeFn_sub U V),
    productStepClass_bounded_ae_eq p hBmeas H σ hH hσ hK hHbound hσbound,
    productClass_ae_eq T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
      hσ hK hHbound hσbound] with z hs hu hv
  change (U - V) z = U z - V z at hs
  change U z = leftStep p H z.1 z.2 * σ z.1 z.2 at hu
  change V z = H z.1 z.2 * σ z.1 z.2 at hv
  rw [hs, hu, hv]

/-- The literal weighted increment sum has the exact error given by Itô isometry. -/
theorem mean_square_error_eq (hB : IsPreBrownianReal B μ)
    {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (H σ : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {K C : ℝ} (hK : 0 ≤ K)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    (∫ ω, (incrementSum p H
        (itoContinuousMod T hBmeas (boundedClass T hBmeas σ hσ hσbound)) ω -
      itoIntegralCLM_T hB T hBmeas
        (productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
          hσ hK hHbound hσbound) ω) ^ 2 ∂μ) =
      ∫ z, (leftStep p H z.1 z.2 * σ z.1 z.2 - H z.1 z.2 * σ z.1 z.2) ^ 2
        ∂(timeMeasure_T T).prod μ := by
  let φ := boundedClass T hBmeas σ hσ hσbound
  let U := productStepClass p hBmeas H K hK φ
  let V := productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
    hσ hK hHbound hσbound
  let I := itoIntegralCLM_T hB T hBmeas
  have hi :
      (∫ ω, (incrementSum p H (itoContinuousMod T hBmeas φ) ω - I V ω) ^ 2 ∂μ) =
        ‖I U - I V‖ ^ 2 := by
    rw [lp_two_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (I U) (I V),
      itoIntegral_productStepClass hB p hBmeas hBcont H hH hK hHbound φ] with ω hs hu
    change (I U - I V) ω = I U ω - I V ω at hs
    rw [hs, hu]
  change (∫ ω, (incrementSum p H (itoContinuousMod T hBmeas φ) ω - I V ω) ^ 2 ∂μ) = _
  rw [hi, ← map_sub, itoIntegralCLM_T_norm]
  exact productStepClass_error_norm_sq p hBmeas H σ hH hleft hσ hK hHbound hσbound

/-- Genuine second moments and vanishing mean-square error imply convergence
in measure, by the explicit square Markov bound. -/
theorem tendstoInMeasure_of_mean_square {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun k => ∫ ω, (f k ω - g ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g := by
  apply tendstoInMeasure_iff_measureReal_norm.2
  intro ε hε
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_)
    (by simpa only [zero_div] using hlim.div_const (ε ^ 2))
  have hsub : {ω | ε ≤ ‖f k ω - g ω‖} ⊆ {ω | ε ^ 2 ≤ (f k ω - g ω) ^ 2} := by
    intro ω hω
    change ε ^ 2 ≤ (f k ω - g ω) ^ 2
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ hε.le hω 2
  calc
    _ ≤ μ.real {ω | ε ^ 2 ≤ (f k ω - g ω) ^ 2} := measureReal_mono hsub
    _ ≤ (∫ ω, (f k ω - g ω) ^ 2 ∂μ) / ε ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hε)).2
      simpa only [mul_comm, Pi.sub_apply] using
        mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall (fun ω => sq_nonneg (f k ω - g ω)))
          ((hf k).sub hg).integrable_sq (ε ^ 2)

section Limits

variable {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ k, Partition T (m k))
    (hBmeas : ∀ t, Measurable (B t)) (H σ : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hσ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) σ)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)), ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))

include hH hleft hσ hK hC hHbound hσbound hmesh hδ

/-- The constructed finite cell sum converges in the actual raw L² space. -/
theorem tendsto_productStepClass :
    Tendsto (fun k => productStepClass (p k) hBmeas H K hK
      (boundedClass T hBmeas σ hσ hσbound)) atTop
      (𝓝 (productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
        hσ hK hHbound hσbound)) := by
  have hsq := product_square_error_tendsto (μ := μ) p (augFiltration (μ := μ) hBmeas)
    H σ hH hleft hσ hK hC hHbound hσbound hmesh hδ
  have hn : Tendsto (fun k => ‖productStepClass (p k) hBmeas H K hK
      (boundedClass T hBmeas σ hσ hσbound) -
      productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
        hσ hK hHbound hσbound‖ ^ 2) atTop (𝓝 0) := by
    simpa only [productStepClass_error_norm_sq (hH := hH) (hleft := hleft)] using hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hn

/-- Continuity of the actual Itô operator gives genuine output L² convergence. -/
theorem tendsto_itoIntegral_productStepClass (hB : IsPreBrownianReal B μ) :
    Tendsto (fun k => itoIntegralCLM_T hB T hBmeas
      (productStepClass (p k) hBmeas H K hK (boundedClass T hBmeas σ hσ hσbound))) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas
        (productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
          hσ hK hHbound hσbound))) :=
  ((itoIntegralCLM_T hB T hBmeas).continuous.tendsto _).comp
    (tendsto_productStepClass p hBmeas H σ hH hleft hσ hK hC hHbound hσbound hmesh hδ)

/-- The literal weighted increments of the fixed volatility integral converge
in the genuine L² space to the actual integral of `H * σ`. -/
theorem tendsto_incrementSumLp (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) :
    Tendsto (fun k => incrementSumLp hB (p k) hBmeas hBcont H hH hK hHbound
      (boundedClass T hBmeas σ hσ hσbound)) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas
        (productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
          hσ hK hHbound hσbound))) := by
  simp_rw [incrementSumLp_eq_itoIntegral]
  exact tendsto_itoIntegral_productStepClass p hBmeas H σ hH hleft hσ hK hC
    hHbound hσbound hmesh hδ hB

/-- Literal mean-square convergence to the actual terminal Itô operator. -/
theorem mean_square_error_tendsto (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) :
    Tendsto (fun k => ∫ ω, (incrementSum (p k) H
        (itoContinuousMod T hBmeas (boundedClass T hBmeas σ hσ hσbound)) ω -
      itoIntegralCLM_T hB T hBmeas
        (productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
          hσ hK hHbound hσbound) ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  simp_rw [mean_square_error_eq hB _ hBmeas hBcont H σ hH hleft hσ hK hHbound hσbound]
  exact product_square_error_tendsto p (augFiltration (μ := μ) hBmeas)
    H σ hH hleft hσ hK hC hHbound hσbound hmesh hδ

/-- The same literal limit targets the actual continuous Itô modification at `T`. -/
theorem mean_square_continuousMod_tendsto (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) :
    Tendsto (fun k => ∫ ω, (incrementSum (p k) H
        (itoContinuousMod T hBmeas (boundedClass T hBmeas σ hσ hσbound)) ω -
      itoContinuousMod T hBmeas
        (productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
          hσ hK hHbound hσbound) T ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  let V := productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
    hσ hK hHbound hσbound
  have heq : (fun ω => itoContinuousMod T hBmeas V T ω) =ᵐ[μ]
      ⇑(itoIntegralCLM_T hB T hBmeas V) := by
    simpa only [itoProcessCLM_terminal_eq] using
      itoContinuousMod_modification hB T hBmeas hBcont V (le_refl T)
  have hi (k : ℕ) :
      (∫ ω, (incrementSum (p k) H
          (itoContinuousMod T hBmeas (boundedClass T hBmeas σ hσ hσbound)) ω -
        itoContinuousMod T hBmeas V T ω) ^ 2 ∂μ) =
      ∫ ω, (incrementSum (p k) H
          (itoContinuousMod T hBmeas (boundedClass T hBmeas σ hσ hσbound)) ω -
        itoIntegralCLM_T hB T hBmeas V ω) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [heq] with ω hω
    rw [hω]
  simp_rw [show productClass T hBmeas H σ
      (hH.isStronglyPredictable_of_leftContinuous hleft) hσ hK hHbound hσbound = V from rfl, hi]
  exact mean_square_error_tendsto p hBmeas H σ hH hleft hσ hK hC hHbound hσbound
    hmesh hδ hB hBcont

/-- The first-order stochastic sum converges in measure to the actual
continuous modification at the terminal time. -/
theorem incrementSum_tendstoInMeasure (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) :
    TendstoInMeasure μ (fun k => incrementSum (p k) H
      (itoContinuousMod T hBmeas (boundedClass T hBmeas σ hσ hσbound))) atTop
      (fun ω => itoContinuousMod T hBmeas
        (productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
          hσ hK hHbound hσbound) T ω) := by
  let V := productClass T hBmeas H σ (hH.isStronglyPredictable_of_leftContinuous hleft)
    hσ hK hHbound hσbound
  have ht : (fun ω => itoContinuousMod T hBmeas V T ω) =ᵐ[μ]
      ⇑(itoIntegralCLM_T hB T hBmeas V) := by
    simpa only [itoProcessCLM_terminal_eq] using
      itoContinuousMod_modification hB T hBmeas hBcont V (le_refl T)
  exact (tendstoInMeasure_of_tendsto_Lp
    (tendsto_itoIntegral_productStepClass p hBmeas H σ hH hleft hσ hK hC
      hHbound hσbound hmesh hδ hB)).congr
        (fun k => itoIntegral_productStepClass hB (p k) hBmeas hBcont H hH hK hHbound
          (boundedClass T hBmeas σ hσ hσbound)) ht.symm

/-- The terminal drift integrals of the product approximations converge in
literal mean square. All time integrals have genuine integrability. -/
theorem drift_square_error_tendsto :
    Tendsto (fun k => ∫ ω,
      ((∫ t, leftStep (p k) H t ω * σ t ω ∂timeMeasure_T T) -
        ∫ t, H t ω * σ t ω ∂timeMeasure_T T) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hV := product_memLp (μ := μ) T (augFiltration (μ := μ) hBmeas) H σ
    (hH.isStronglyPredictable_of_leftContinuous hleft) hσ hK hHbound hσbound
  have hU (k : ℕ) := product_memLp (μ := μ) T (augFiltration (μ := μ) hBmeas)
    (leftStep (p k) H) σ (leftStep_stronglyPredictable (p k) _ H hH hHbound)
    hσ hK (fun t _ ω => leftStep_abs_le (p k) H hK hHbound t ω) hσbound
  have hb (k : ℕ) :
      (∫ ω, ((∫ t, leftStep (p k) H t ω * σ t ω ∂timeMeasure_T T) -
          ∫ t, H t ω * σ t ω ∂timeMeasure_T T) ^ 2 ∂μ) ≤
        (T : ℝ) * ∫ z,
          (leftStep (p k) H z.1 z.2 * σ z.1 z.2 - H z.1 z.2 * σ z.1 z.2) ^ 2
          ∂(timeMeasure_T T).prod μ := by
    have heq :
        (fun ω => (∫ t, leftStep (p k) H t ω * σ t ω ∂timeMeasure_T T) -
            ∫ t, H t ω * σ t ω ∂timeMeasure_T T) =ᵐ[μ]
          fun ω => ∫ t, leftStep (p k) H t ω * σ t ω - H t ω * σ t ω ∂timeMeasure_T T := by
      filter_upwards [((hU k).integrable (by norm_num)).prod_left_ae,
        (hV.integrable (by norm_num)).prod_left_ae] with ω hu hv
      exact (integral_sub hu hv).symm
    have hieq :
        (∫ ω, ((∫ t, leftStep (p k) H t ω * σ t ω ∂timeMeasure_T T) -
            ∫ t, H t ω * σ t ω ∂timeMeasure_T T) ^ 2 ∂μ) =
          ∫ ω, (∫ t, leftStep (p k) H t ω * σ t ω - H t ω * σ t ω
            ∂timeMeasure_T T) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [heq] with ω hω
      exact congrArg (fun x : ℝ => x ^ 2) hω
    rw [hieq]
    exact (SolutionDifferenceEnergy.drift_integral_moments T ((hU k).sub hV)).2
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hb
  simpa only [mul_zero] using
    (product_square_error_tendsto (μ := μ) p (augFiltration (μ := μ) hBmeas)
      H σ hH hleft hσ hK hC hHbound hσbound hmesh hδ).const_mul (T : ℝ)

/-- Actual terminal drift integrals of the product approximations converge in measure. -/
theorem drift_integrals_tendstoInMeasure :
    TendstoInMeasure μ
      (fun k ω => ∫ t, leftStep (p k) H t ω * σ t ω ∂timeMeasure_T T) atTop
      (fun ω => ∫ t, H t ω * σ t ω ∂timeMeasure_T T) := by
  apply tendstoInMeasure_of_mean_square
  · intro k
    exact (SolutionDifferenceEnergy.drift_integral_moments T
      (product_memLp T (augFiltration (μ := μ) hBmeas) (leftStep (p k) H) σ
        (leftStep_stronglyPredictable (p k) _ H hH hHbound) hσ hK
        (fun t _ ω => leftStep_abs_le (p k) H hK hHbound t ω) hσbound)).1
  · exact (SolutionDifferenceEnergy.drift_integral_moments T
      (product_memLp T (augFiltration (μ := μ) hBmeas) H σ
        (hH.isStronglyPredictable_of_leftContinuous hleft) hσ hK hHbound hσbound)).1
  · exact drift_square_error_tendsto p hBmeas H σ hH hleft hσ hK hC hHbound hσbound hmesh hδ

end Limits

/-- The deterministic weighted cell-integral sum is the integral of the literal
left-step product whenever the original time path is integrable. -/
theorem integral_leftStep_mul {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H b : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hb : Integrable (fun t => b t ω) (timeMeasure_T T)) :
    (∫ t, leftStep p H t ω * b t ω ∂timeMeasure_T T) =
      ∑ i : Fin n, H (p.time i.castSucc) ω *
        ∫ t in Ioc (p.time i.castSucc) (p.time i.succ), b t ω ∂timeMeasure_T T := by
  classical
  have heq (t : ℝ≥0) : leftStep p H t ω * b t ω =
      ∑ i : Fin n, (Ioc (p.time i.castSucc) (p.time i.succ)).indicator
        (fun s => H (p.time i.castSucc) ω * b s ω) t := by
    rw [leftStep, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t ∈ Ioc (p.time i.castSucc) (p.time i.succ) <;> simp [ht]
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (hb.const_mul (H (p.time i.castSucc) ω)).indicator measurableSet_Ioc)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator measurableSet_Ioc, integral_const_mul]

/-- The literal weighted increments of the actual drift are exactly the
left-step product integral on every integrable time path. -/
theorem drift_incrementSum_eq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H b : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hb : Integrable (fun t => b t ω) (timeMeasure_T T)) :
    incrementSum p H (fun t ω => DriftQuadraticVariation.drift (fun s => b s ω) t) ω =
      ∫ t, leftStep p H t ω * b t ω ∂timeMeasure_T T := by
  classical
  rw [integral_leftStep_mul p H b ω hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [DriftQuadraticVariation.drift_sub_eq_integral (p.left_le_right i)
    (p.node_mem i.succ).2 hb]
  congr 1
  have hsub : Ioc (p.time i.castSucc) (p.time i.succ) ⊆ Ioc 0 T := by
    intro t ht
    exact ⟨lt_of_le_of_lt bot_le ht.1, ht.2.trans (p.node_mem i.succ).2⟩
  rw [timeMeasure_T, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]

/-- The first-order drift sum converges in measure, with the drift defined by
its actual Lebesgue integral. -/
theorem drift_incrementSum_tendstoInMeasure {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) (hBmeas : ∀ t, Measurable (B t))
    (H b : ℝ≥0 → Ω → ℝ)
    (hH : StronglyAdapted (augFiltration (μ := μ) hBmeas) H)
    (hleft : ∀ ω, IsLeftContinuous (fun t => H t ω))
    (hb : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) b)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hHbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K)
    (hbbound : ∀ t ∈ Icc 0 T, ∀ ω, |b t ω| ≤ C)
    {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)), ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure μ
      (fun k => incrementSum (p k) H (fun t ω => DriftQuadraticVariation.drift (fun s => b s ω) t))
      atTop (fun ω => ∫ t, H t ω * b t ω ∂timeMeasure_T T) := by
  apply (drift_integrals_tendstoInMeasure p hBmeas H b hH hleft hb hK hC
    hHbound hbbound hmesh hδ).congr_left
  intro k
  filter_upwards [(bounded_memLp (μ := μ) (augFiltration (μ := μ) hBmeas)
    b hb hbbound).integrable (by norm_num) |>.prod_left_ae] with ω hω
  exact (drift_incrementSum_eq (p k) H b ω hω).symm

end ItoPort.ItoProductApproximation
