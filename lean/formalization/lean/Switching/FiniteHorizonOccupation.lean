import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Occupation measures of an actual measurable process on a finite horizon

The source measure is Lebesgue time on `(0,T]` times the probability-space
measure. Its pushforward by the jointly measurable state process is the
unnormalized occupation measure; division by `T` gives its normalization.
For a finite measurable label process we also construct each label's state
occupation measure and prove that their sum is the state occupation measure.

These are finite-horizon measure constructions and Fubini identities. There
is no CIR existence, Dynkin formula, stationary marginal, balance equation,
switching counting measure, or long-time limit assumed or proved here.
-/

noncomputable section

namespace Switching.FiniteHorizonOccupation

open Set MeasureTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Lebesgue time restricted to the finite horizon `(0,T]`. -/
def timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

@[simp] theorem timeMeasure_univ (T : ℝ) :
    timeMeasure T univ = ENNReal.ofReal T := by
  simp [timeMeasure, Real.volume_Ioc]

instance timeMeasure_finite (T : ℝ) : IsFiniteMeasure (timeMeasure T) where
  measure_univ_lt_top := by simp

/-- Time is the first coordinate, the sample point the second. -/
def source (P : Measure Ω) (T : ℝ) : Measure (ℝ × Ω) :=
  (timeMeasure T).prod P

instance source_finite (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ) :
    IsFiniteMeasure (source P T) := by
  unfold source
  infer_instance

@[simp] theorem source_univ (P : Measure Ω) [SFinite P] (T : ℝ) :
    source P T univ = ENNReal.ofReal T * P univ := by
  change (timeMeasure T).prod P univ = _
  rw [← univ_prod_univ, Measure.prod_prod]
  simp

/-- The unnormalized state occupation measure. Its interpretation requires
joint measurability of `X`; the theorems below state that assumption. -/
def raw (P : Measure Ω) (T : ℝ) (X : ℝ × Ω → E) : Measure E :=
  Measure.map X (source P T)

/-- The normalized state occupation measure, used only with `0 < T`. -/
def occupation (P : Measure Ω) (T : ℝ) (X : ℝ × Ω → E) : Measure E :=
  (ENNReal.ofReal T)⁻¹ • raw P T X

instance raw_finite (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ) (X : ℝ × Ω → E) :
    IsFiniteMeasure (raw P T X) := by
  unfold raw
  infer_instance

theorem raw_apply (P : Measure Ω) (T : ℝ) {X : ℝ × Ω → E}
    (hX : Measurable X) {s : Set E} (hs : MeasurableSet s) :
    raw P T X s = source P T (X ⁻¹' s) :=
  Measure.map_apply hX hs

theorem raw_univ (P : Measure Ω) [SFinite P] (T : ℝ) {X : ℝ × Ω → E}
    (hX : Measurable X) :
    raw P T X univ = ENNReal.ofReal T * P univ := by
  rw [raw_apply P T hX MeasurableSet.univ]
  simp

theorem occupation_univ (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {X : ℝ × Ω → E} (hX : Measurable X) :
    occupation P T X univ = 1 := by
  simp only [occupation, Measure.smul_apply, smul_eq_mul, raw_univ P T hX,
    measure_univ, mul_one]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hT)) ENNReal.ofReal_ne_top

theorem occupation_probability (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {X : ℝ × Ω → E} (hX : Measurable X) :
    IsProbabilityMeasure (occupation P T X) :=
  ⟨occupation_univ P hT hX⟩

theorem integrable_raw_iff (P : Measure Ω) (T : ℝ) {X : ℝ × Ω → E}
    (hX : Measurable X) {f : E → ℝ} (hf : Measurable f) :
    Integrable f (raw P T X) ↔ Integrable (fun z => f (X z)) (source P T) :=
  integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable

/-- Pushforward integral identity; no integrability hypothesis is needed for
this identity of Bochner integrals, but Fubini below does require one. -/
theorem integral_raw (P : Measure Ω) (T : ℝ) {X : ℝ × Ω → E}
    (hX : Measurable X) {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂raw P T X = ∫ z, f (X z) ∂source P T :=
  integral_map hX.aemeasurable hf.aestronglyMeasurable

/-- State occupation integral as the integral of the time-marginal expectations. -/
theorem integral_raw_eq_time_expectation (P : Measure Ω) [IsFiniteMeasure P]
    (T : ℝ) {X : ℝ × Ω → E} (hX : Measurable X) {f : E → ℝ}
    (hf : Measurable f) (hint : Integrable (fun z => f (X z)) (source P T)) :
    ∫ x, f x ∂raw P T X = ∫ t in Ioc 0 T, ∫ ω, f (X (t, ω)) ∂P := by
  rw [integral_raw P T hX hf]
  exact integral_prod _ hint

/-- The same integral as the expectation of the sample-path time integral. -/
theorem integral_raw_eq_expected_time_integral (P : Measure Ω) [IsFiniteMeasure P]
    (T : ℝ) {X : ℝ × Ω → E} (hX : Measurable X) {f : E → ℝ}
    (hf : Measurable f) (hint : Integrable (fun z => f (X z)) (source P T)) :
    ∫ x, f x ∂raw P T X = ∫ ω, (∫ t in Ioc 0 T, f (X (t, ω))) ∂P := by
  rw [integral_raw P T hX hf]
  exact integral_prod_symm _ hint

theorem integral_occupation (P : Measure Ω) {T : ℝ} (hT : 0 ≤ T)
    {X : ℝ × Ω → E} (hX : Measurable X) {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂occupation P T X = T⁻¹ * ∫ z, f (X z) ∂source P T := by
  rw [occupation, integral_smul_measure, integral_raw P T hX hf]
  simp [ENNReal.toReal_ofReal hT]

theorem integral_occupation_eq_expected_time_integral
    (P : Measure Ω) [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {X : ℝ × Ω → E} (hX : Measurable X) {f : E → ℝ}
    (hf : Measurable f) (hint : Integrable (fun z => f (X z)) (source P T)) :
    ∫ x, f x ∂occupation P T X =
      T⁻¹ * ∫ ω, (∫ t in Ioc 0 T, f (X (t, ω))) ∂P := by
  rw [integral_occupation P hT hX hf]
  exact congrArg (T⁻¹ * ·) (integral_prod_symm _ hint)

theorem occupation_finite (P : Measure Ω) [IsFiniteMeasure P]
    {T : ℝ} (hT : 0 < T) (X : ℝ × Ω → E) :
    IsFiniteMeasure (occupation P T X) where
  measure_univ_lt_top := by
    change (ENNReal.ofReal T)⁻¹ * raw P T X univ < ⊤
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hT))
      (measure_lt_top _ _)

theorem integrable_occupation_iff (P : Measure Ω) {T : ℝ} (hT : 0 < T)
    {X : ℝ × Ω → E} (hX : Measurable X) {f : E → ℝ} (hf : Measurable f) :
    Integrable f (occupation P T X) ↔ Integrable (fun z => f (X z)) (source P T) := by
  rw [occupation, integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hT)))]
  exact integrable_raw_iff P T hX hf

/-- A measurable state-space support property passes to the occupation measure. -/
theorem occupation_ae_mem (P : Measure Ω) (T : ℝ) {X : ℝ × Ω → E}
    (hX : Measurable X) {s : Set E} (hs : MeasurableSet s)
    (h : ∀ᵐ z ∂source P T, X z ∈ s) : ∀ᵐ x ∂occupation P T X, x ∈ s := by
  exact Measure.ae_smul_measure ((ae_map_iff hX.aemeasurable hs).mpr h) _

section Labels

variable {Label : Type*} [MeasurableSpace Label] [MeasurableSingletonClass Label]

/-- Time/sample points at which the current label equals `i`. -/
def labelSource (P : Measure Ω) (T : ℝ) (A : ℝ × Ω → Label) (i : Label) :
    Measure (ℝ × Ω) :=
  (source P T).restrict (A ⁻¹' {i})

/-- The raw state occupation for one label of the actual label process. -/
def rawLabel (P : Measure Ω) (T : ℝ) (A : ℝ × Ω → Label) (X : ℝ × Ω → E)
    (i : Label) : Measure E := Measure.map X (labelSource P T A i)

/-- The normalized labelwise state occupation. -/
def labelOccupation (P : Measure Ω) (T : ℝ) (A : ℝ × Ω → Label)
    (X : ℝ × Ω → E) (i : Label) : Measure E :=
  (ENNReal.ofReal T)⁻¹ • rawLabel P T A X i

instance labelSource_finite (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ)
    (A : ℝ × Ω → Label) (i : Label) : IsFiniteMeasure (labelSource P T A i) := by
  unfold labelSource
  infer_instance

instance rawLabel_finite (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ)
    (A : ℝ × Ω → Label) (X : ℝ × Ω → E) (i : Label) :
    IsFiniteMeasure (rawLabel P T A X i) := by
  unfold rawLabel
  infer_instance

omit [MeasurableSpace Label] [MeasurableSingletonClass Label] in
theorem labelOccupation_finite (P : Measure Ω) [IsFiniteMeasure P] {T : ℝ}
    (hT : 0 < T) (A : ℝ × Ω → Label) (X : ℝ × Ω → E) (i : Label) :
    IsFiniteMeasure (labelOccupation P T A X i) where
  measure_univ_lt_top := by
    change (ENNReal.ofReal T)⁻¹ * rawLabel P T A X i univ < ⊤
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hT))
      (measure_lt_top _ _)

omit [MeasurableSpace Label] [MeasurableSingletonClass Label] in
theorem rawLabel_apply (P : Measure Ω) (T : ℝ) (A : ℝ × Ω → Label)
    {X : ℝ × Ω → E} (hX : Measurable X) (i : Label)
    {s : Set E} (hs : MeasurableSet s) :
    rawLabel P T A X i s = source P T (X ⁻¹' s ∩ A ⁻¹' {i}) := by
  rw [rawLabel, Measure.map_apply hX hs, labelSource,
    Measure.restrict_apply (hX hs)]

omit [MeasurableSpace Label] [MeasurableSingletonClass Label] in
theorem rawLabel_univ (P : Measure Ω) (T : ℝ) (A : ℝ × Ω → Label)
    {X : ℝ × Ω → E} (hX : Measurable X) (i : Label) :
    rawLabel P T A X i univ = source P T (A ⁻¹' {i}) := by
  rw [rawLabel_apply P T A hX i MeasurableSet.univ]
  simp

theorem sum_labelSource [Fintype Label] (P : Measure Ω) (T : ℝ)
    {A : ℝ × Ω → Label} (hA : Measurable A) :
    ∑ i, labelSource P T A i = source P T := by
  have hd : Pairwise (fun i j => Disjoint (A ⁻¹' {i}) (A ⁻¹' {j})) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    exact hij (hzi.symm.trans hzj)
  have hp : (⋃ i, A ⁻¹' {i}) = univ := by ext z; simp
  have h := Measure.restrict_iUnion (μ := source P T) hd
    (fun i => hA (measurableSet_singleton i))
  rw [hp, Measure.restrict_univ, Measure.sum_fintype] at h
  exact h.symm

theorem sum_rawLabel [Fintype Label] (P : Measure Ω) (T : ℝ)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X) :
    ∑ i, rawLabel P T A X i = raw P T X := by
  unfold rawLabel raw
  rw [← Measure.map_finset_sum' hX.aemeasurable, sum_labelSource P T hA]

theorem sum_labelOccupation [Fintype Label] (P : Measure Ω) (T : ℝ)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X) :
    ∑ i, labelOccupation P T A X i = occupation P T X := by
  simp only [labelOccupation, ← Finset.smul_sum, sum_rawLabel P T hA hX, occupation]

theorem sum_labelOccupation_mass [Fintype Label] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X) :
    ∑ i, labelOccupation P T A X i univ = 1 := by
  have h := congrArg (fun μ : Measure E => μ univ) (sum_labelOccupation P T hA hX)
  simpa [Measure.finsetSum_apply, occupation_univ P hT hX] using h

theorem sum_labelOccupation_real_mass [Fintype Label] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 < T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X) :
    ∑ i, (labelOccupation P T A X i).real univ = 1 := by
  have : ∀ i, IsFiniteMeasure (labelOccupation P T A X i) :=
    fun i => labelOccupation_finite P hT A X i
  have h := congrArg ENNReal.toReal (sum_labelOccupation_mass P hT hA hX)
  simpa only [measureReal_def, ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),
    ENNReal.toReal_one] using h

omit [MeasurableSpace Label] [MeasurableSingletonClass Label] in
theorem labelOccupation_le (P : Measure Ω) (T : ℝ) (A : ℝ × Ω → Label)
    {X : ℝ × Ω → E} (hX : Measurable X) (i : Label) :
    labelOccupation P T A X i ≤ occupation P T X := by
  apply Measure.le_iff.mpr
  intro s hs
  change (ENNReal.ofReal T)⁻¹ * rawLabel P T A X i s ≤
    (ENNReal.ofReal T)⁻¹ * raw P T X s
  exact mul_le_mul_right (Measure.map_mono Measure.restrict_le_self hX s) _

omit [MeasurableSpace Label] [MeasurableSingletonClass Label] in
theorem labelOccupation_ae_mem (P : Measure Ω) (T : ℝ) (A : ℝ × Ω → Label)
    {X : ℝ × Ω → E} (hX : Measurable X) {s : Set E} (hs : MeasurableSet s)
    (h : ∀ᵐ z ∂source P T, X z ∈ s) (i : Label) :
    ∀ᵐ x ∂labelOccupation P T A X i, x ∈ s :=
  ae_mono (labelOccupation_le P T A hX i) (occupation_ae_mem P T hX hs h)

/-- The labelwise integral is the source-space integral with the actual
label event's indicator. No balance or stationarity condition is used. -/
theorem integral_rawLabel (P : Measure Ω) (T : ℝ)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    {f : E → ℝ} (hf : Measurable f) (i : Label) :
    ∫ x, f x ∂rawLabel P T A X i =
      ∫ z, (A ⁻¹' {i}).indicator (fun z => f (X z)) z ∂source P T := by
  rw [rawLabel, integral_map hX.aemeasurable hf.aestronglyMeasurable]
  exact (integral_indicator (hA (measurableSet_singleton i))).symm

theorem integrable_rawLabel_iff (P : Measure Ω) (T : ℝ)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    {f : E → ℝ} (hf : Measurable f) (i : Label) :
    Integrable f (rawLabel P T A X i) ↔
      Integrable ((A ⁻¹' {i}).indicator (fun z => f (X z))) (source P T) := by
  rw [rawLabel, integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable]
  exact (integrable_indicator_iff (hA (measurableSet_singleton i))).symm

theorem integral_labelOccupation (P : Measure Ω) {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    {f : E → ℝ} (hf : Measurable f) (i : Label) :
    ∫ x, f x ∂labelOccupation P T A X i =
      T⁻¹ * ∫ z, (A ⁻¹' {i}).indicator (fun z => f (X z)) z ∂source P T := by
  rw [labelOccupation, integral_smul_measure, integral_rawLabel P T hA hX hf i]
  simp [ENNReal.toReal_ofReal hT]

theorem integral_labelOccupation_eq_expected_time_integral
    (P : Measure Ω) [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    {f : E → ℝ} (hf : Measurable f) (i : Label)
    (hint : Integrable ((A ⁻¹' {i}).indicator (fun z => f (X z))) (source P T)) :
    ∫ x, f x ∂labelOccupation P T A X i =
      T⁻¹ * ∫ ω, (∫ t in Ioc 0 T,
        (A ⁻¹' {i}).indicator (fun z => f (X z)) (t, ω)) ∂P := by
  rw [integral_labelOccupation P hT hA hX hf i]
  exact congrArg (T⁻¹ * ·) (integral_prod_symm _ hint)

theorem integrable_labelOccupation_iff (P : Measure Ω) {T : ℝ} (hT : 0 < T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    {f : E → ℝ} (hf : Measurable f) (i : Label) :
    Integrable f (labelOccupation P T A X i) ↔
      Integrable ((A ⁻¹' {i}).indicator (fun z => f (X z))) (source P T) := by
  rw [labelOccupation,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hT)))]
  exact integrable_rawLabel_iff P T hA hX hf i

/-- Integrability of the actual selected reward suffices for each label's
occupation reward integral; unselected rewards need no global integrability. -/
theorem reward_integrable (P : Measure Ω) {T : ℝ} (hT : 0 < T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    (R : Label → E → ℝ) (hR : ∀ i, Measurable (R i))
    (hint : Integrable (fun z => R (A z) (X z)) (source P T)) (i : Label) :
    Integrable (R i) (labelOccupation P T A X i) := by
  rw [integrable_labelOccupation_iff P hT hA hX (hR i) i]
  have heq : (A ⁻¹' {i}).indicator (fun z => R i (X z)) =
      (A ⁻¹' {i}).indicator (fun z => R (A z) (X z)) := by
    classical
    funext z
    by_cases hz : A z = i <;> simp [Set.indicator, hz]
  rw [heq]
  exact hint.indicator (hA (measurableSet_singleton i))

/-- The sum of the actual label occupation rewards equals the time/sample
integral of the selected running reward. -/
theorem sum_integral_reward [Fintype Label] (P : Measure Ω) {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    (R : Label → E → ℝ) (hR : ∀ i, Measurable (R i))
    (hint : Integrable (fun z => R (A z) (X z)) (source P T)) :
    ∑ i, ∫ x, R i x ∂labelOccupation P T A X i =
      T⁻¹ * ∫ z, R (A z) (X z) ∂source P T := by
  classical
  have heq (i : Label) : (A ⁻¹' {i}).indicator (fun z => R i (X z)) =
      (A ⁻¹' {i}).indicator (fun z => R (A z) (X z)) := by
    funext z
    by_cases hz : A z = i <;> simp [Set.indicator, hz]
  simp_rw [integral_labelOccupation P hT hA hX (hR _) _, heq]
  rw [← Finset.mul_sum, ← integral_finsetSum _
    (fun i _ => hint.indicator (hA (measurableSet_singleton i)))]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by simp [Set.indicator])

/-- Finite-horizon running reward, written as an expectation of a sample-path
time integral, agrees with the actual label occupation objective's running term. -/
theorem sum_integral_reward_eq_expected_time_integral [Fintype Label]
    (P : Measure Ω) [IsFiniteMeasure P] {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ × Ω → Label} (hA : Measurable A) {X : ℝ × Ω → E} (hX : Measurable X)
    (R : Label → E → ℝ) (hR : ∀ i, Measurable (R i))
    (hint : Integrable (fun z => R (A z) (X z)) (source P T)) :
    ∑ i, ∫ x, R i x ∂labelOccupation P T A X i =
      T⁻¹ * ∫ ω, (∫ t in Ioc 0 T, R (A (t, ω)) (X (t, ω))) ∂P := by
  rw [sum_integral_reward P hT hA hX R hR hint]
  exact congrArg (T⁻¹ * ·) (integral_prod_symm _ hint)

end Labels

end Switching.FiniteHorizonOccupation
