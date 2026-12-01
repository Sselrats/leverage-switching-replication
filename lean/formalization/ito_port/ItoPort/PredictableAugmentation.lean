import ItoPort.CIRPredictable
import MathFin.Foundations.ItoIntegralProcessLocalMartingaleGeneral

/-!
# Removing measurable-null augmentation from finite-horizon predictable L² inputs

The augmentation here is exactly `augFiltration`: it adjoins ambient-measurable
null sets to the Brownian natural filtration. It is not a right-continuous or
arbitrary usual augmentation. An augmented-predictable, product-L² real process
has an actual raw-predictable L² representative on every finite horizon. The
representative is constructed by conditional expectation on the raw predictable
σ-algebra; its equality to the input holds for the ordinary time × probability
measure, not merely for a totalized real integral.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoLocalMartingale MathFin.ItoIntegralProcessLocalMartingaleGeneral

namespace ItoPort.PredictableAugmentation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- An ambient-measurable null modification of a measurable set belongs to the
original σ-algebra augmented by ambient-measurable null sets. -/
theorem measurableSet_sup_nulls_of_ae_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {s t : Set Ω} (hs : MeasurableSet[mΩ] s) (ht : MeasurableSet[m] t)
    (hst : s =ᵐ[μ] t) : MeasurableSet[m ⊔ nullsAlg mΩ μ] s := by
  have hst0 : μ (s \ t) = 0 := ae_le_set.1 hst.le
  have hts0 : μ (t \ s) = 0 := ae_le_set.1 hst.symm.le
  have hstn : MeasurableSet[nullsAlg mΩ μ] (s \ t) :=
    MeasurableSpace.measurableSet_generateFrom ⟨hs.diff (hm t ht), hst0⟩
  have htsn : MeasurableSet[nullsAlg mΩ μ] (t \ s) :=
    MeasurableSpace.measurableSet_generateFrom ⟨(hm t ht).diff hs, hts0⟩
  have heq : s = (t \ (t \ s)) ∪ (s \ t) := by ext x; simp; tauto
  rw [heq]
  have hml : m ≤ m ⊔ nullsAlg mΩ μ := le_sup_left
  have hnl : nullsAlg mΩ μ ≤ m ⊔ nullsAlg mΩ μ := le_sup_right
  exact (MeasurableSet.diff (hml t ht) (hnl _ htsn)).union (hnl _ hstn)

variable {B : ℝ≥0 → Ω → ℝ}

/-- Predictable null augmentation in space is contained in measurable-null
augmentation of the predictable σ-algebra on time × space. -/
theorem predictable_le_sup_nulls [SFinite μ] (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) :
    (augFiltration (μ := μ) hBmeas).predictable ≤
      (natFiltration hBmeas).predictable ⊔
        nullsAlg inferInstance ((timeMeasure_T T).prod μ) := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    obtain ⟨A', hA', hAA'⟩ := exists_ae_eq_of_sup_nulls hA
    exact measurableSet_sup_nulls_of_ae_eq (natFiltration hBmeas).predictable_le_prod
      ((measurableSet_singleton (⊥ : ℝ≥0)).prod
        ((augFiltration (μ := μ) hBmeas).le ⊥ A hA))
      (measurableSet_predictable_singleton_bot_prod hA')
      (Measure.set_prod_ae_eq EventuallyEq.rfl hAA')
  · intro t A hA
    obtain ⟨A', hA', hAA'⟩ := exists_ae_eq_of_sup_nulls hA
    exact measurableSet_sup_nulls_of_ae_eq (natFiltration hBmeas).predictable_le_prod
      (measurableSet_Ioi.prod ((augFiltration (μ := μ) hBmeas).le t A hA))
      (measurableSet_predictable_Ioi_prod hA')
      (Measure.set_prod_ae_eq EventuallyEq.rfl hAA')

/-- Conditional expectation gives a concrete raw-predictable representative. -/
def rawRepresentative (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (f : ℝ≥0 × Ω → ℝ) : ℝ≥0 × Ω → ℝ :=
  ((timeMeasure_T T).prod μ)[f | (natFiltration hBmeas).predictable]

theorem rawRepresentative_stronglyMeasurable (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (f : ℝ≥0 × Ω → ℝ) :
    StronglyMeasurable[(natFiltration hBmeas).predictable]
      (rawRepresentative (μ := μ) T hBmeas f) :=
  stronglyMeasurable_condExp

variable [IsFiniteMeasure μ]

/-- The representative equals the augmented-predictable input for the ordinary
product measure. Integrability is enough for this part of the construction. -/
theorem rawRepresentative_ae_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hfi : Integrable f ((timeMeasure_T T).prod μ)) :
    rawRepresentative (μ := μ) T hBmeas f =ᵐ[(timeMeasure_T T).prod μ] f := by
  have hm : (natFiltration hBmeas).predictable ⊔
      nullsAlg inferInstance ((timeMeasure_T T).prod μ) ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    sup_le (natFiltration hBmeas).predictable_le_prod nullsAlg_le
  have : SigmaFinite (((timeMeasure_T T).prod μ).trim hm) :=
    (isFiniteMeasure_trim hm).toSigmaFinite
  have hfix := condExp_of_stronglyMeasurable hm
    (hf.mono (predictable_le_sup_nulls T hBmeas)) hfi
  exact (condExp_sup_nulls (natFiltration hBmeas).predictable_le_prod hfi).symm.trans
    (Filter.EventuallyEq.of_eq hfix)

theorem rawRepresentative_memLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    MemLp (rawRepresentative (μ := μ) T hBmeas f) 2
      ((timeMeasure_T T).prod μ) :=
  hf2.ae_eq (rawRepresentative_ae_eq T hBmeas hf (hf2.integrable (by norm_num))).symm

theorem rawRepresentative_memLp_trim (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    MemLp (rawRepresentative (μ := μ) T hBmeas f) 2
      (trimMeasure_T (μ := μ) T hBmeas) :=
  CIRPredictable.memLp_trimMeasure_T_of_predictable T hBmeas
    (Y := Function.curry (rawRepresentative (μ := μ) T hBmeas f))
    (rawRepresentative_stronglyMeasurable T hBmeas f)
    (rawRepresentative_memLp T hBmeas hf hf2)

/-- The actual raw predictable L² class accepted by `itoIntegralCLM_T`. -/
def rawClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  (rawRepresentative_memLp_trim T hBmeas hf hf2).toLp
    (rawRepresentative (μ := μ) T hBmeas f)

theorem rawClass_ae_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    (rawClass T hBmeas hf hf2 : ℝ≥0 × Ω → ℝ)
      =ᵐ[(timeMeasure_T T).prod μ] f := by
  have hrep : (rawClass T hBmeas hf hf2 : ℝ≥0 × Ω → ℝ)
      =ᵐ[(timeMeasure_T T).prod μ] rawRepresentative (μ := μ) T hBmeas f :=
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (MemLp.coeFn_toLp (rawRepresentative_memLp_trim T hBmeas hf hf2))
  exact hrep.trans (rawRepresentative_ae_eq T hBmeas hf (hf2.integrable (by norm_num)))

/-- The raw class depends only on the ordinary product-a.e. input class. -/
theorem rawClass_congr (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f g : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ))
    (hg : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] g)
    (hg2 : MemLp g 2 ((timeMeasure_T T).prod μ))
    (hfg : f =ᵐ[(timeMeasure_T T).prod μ] g) :
    rawClass T hBmeas hf hf2 = rawClass T hBmeas hg hg2 := by
  apply Lp.ext
  exact ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    ((rawClass_ae_eq T hBmeas hf hf2).trans
      (hfg.trans (rawClass_ae_eq T hBmeas hg hg2).symm))

/-- The construction preserves the ordinary product-measure L² seminorm. -/
theorem rawClass_norm (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    ‖rawClass T hBmeas hf hf2‖ =
      (eLpNorm f 2 ((timeMeasure_T T).prod μ)).toReal := by
  rw [rawClass, Lp.norm_toLp]
  have hnorm : eLpNorm (rawRepresentative (μ := μ) T hBmeas f) 2
      (trimMeasure_T (μ := μ) T hBmeas) =
      eLpNorm (rawRepresentative (μ := μ) T hBmeas f) 2
        ((timeMeasure_T T).prod μ) :=
    eLpNorm_trim _ (rawRepresentative_stronglyMeasurable (μ := μ) T hBmeas f)
  rw [hnorm, eLpNorm_congr_ae (rawRepresentative_ae_eq T hBmeas hf
    (hf2.integrable (by norm_num)))]

/-- Augmented-predictable inputs can be inserted into the existing raw Itô
operator without postulating a new stochastic integral. -/
def terminalIntegral [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) : Lp ℝ 2 μ :=
  itoIntegralCLM_T hB T hBmeas (rawClass T hBmeas hf hf2)

theorem terminalIntegral_integrable [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    Integrable (terminalIntegral hB T hBmeas hf hf2 : Ω → ℝ) μ :=
  (Lp.memLp _).integrable (by norm_num)

theorem terminalIntegral_centered [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    ∫ ω, terminalIntegral hB T hBmeas hf hf2 ω ∂μ = 0 :=
  MathFin.ItoIntegralProcessGeneral.integral_itoIntegralCLM_T hB T hBmeas _

theorem terminalIntegral_norm [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) {f : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[(augFiltration (μ := μ) hBmeas).predictable] f)
    (hf2 : MemLp f 2 ((timeMeasure_T T).prod μ)) :
    ‖terminalIntegral hB T hBmeas hf hf2‖ =
      (eLpNorm f 2 ((timeMeasure_T T).prod μ)).toReal := by
  rw [terminalIntegral, itoIntegralCLM_T_norm, rawClass_norm]

end ItoPort.PredictableAugmentation

end
