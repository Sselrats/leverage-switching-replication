import ItoPort.PredictableAugmentation
import MathFin.Foundations.ItoIntegralBrownian

/-!
# Bounded augmented past factors in actual elementary Itô integrals

Conditional expectation onto the raw past sigma-algebra, followed by clipping
to `[-K,K]`, constructs an everywhere bounded raw-measurable representative of
an augmented-measurable bounded factor. Its equality to the original factor is
proved almost everywhere.

The single-cell class is the existing `simpleAssembly_T` applied to the existing
`stepSP` of that representative. Its coefficient is identified for the ordinary
time-times-probability measure, and its actual Itô integral is the original
augmented factor times the Brownian increment.
-/

noncomputable section

namespace ItoPort.AugmentedPastFactor

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale MathFin.ItoIntegralProcessLocalMartingaleGeneral
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoIntegralBrownian
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A concrete raw representative whose bound holds at every outcome. -/
def boundedRepresentative (m : MeasurableSpace Ω) (K : ℝ) (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  max (-K) (min K (μ[Z | m] ω))

theorem boundedRepresentative_stronglyMeasurable
    (m : MeasurableSpace Ω) (K : ℝ) (Z : Ω → ℝ) :
    StronglyMeasurable[m] (boundedRepresentative (μ := μ) m K Z) := by
  exact (measurable_const.max (measurable_const.min
    stronglyMeasurable_condExp.measurable)).stronglyMeasurable

theorem boundedRepresentative_bound
    (m : MeasurableSpace Ω) (K : ℝ) (Z : Ω → ℝ) (hK : 0 ≤ K) (ω : Ω) :
    |boundedRepresentative (μ := μ) m K Z ω| ≤ K := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Augmented measurability and the a.e. bound are sufficient: no raw
measurability or pointwise bound on the original factor is assumed. -/
theorem boundedRepresentative_ae_eq [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {K : ℝ} {Z : Ω → ℝ}
    (hZ : StronglyMeasurable[m ⊔ nullsAlg mΩ μ] Z)
    (_hK : 0 ≤ K) (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    boundedRepresentative (μ := μ) m K Z =ᵐ[μ] Z := by
  have haug : m ⊔ nullsAlg mΩ μ ≤ mΩ := sup_le hm nullsAlg_le
  have hZi : Integrable Z μ := by
    apply (integrable_const K).mono' (hZ.mono haug).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hbound
  have : SigmaFinite (μ.trim haug) := (isFiniteMeasure_trim haug).toSigmaFinite
  have hfix := condExp_of_stronglyMeasurable haug hZ hZi
  have hrep : μ[Z | m] =ᵐ[μ] Z :=
    (condExp_sup_nulls hm hZi).symm.trans (EventuallyEq.of_eq hfix)
  filter_upwards [hrep, hbound] with ω hr hb
  rcases abs_le.mp hb with ⟨hlo, hhi⟩
  simp only [boundedRepresentative, hr, min_eq_right hhi, max_eq_right hlo]

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The existing bounded elementary process with the constructed raw past factor. -/
def stepProcess (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K) : TBoundedSP T hBmeas :=
  stepSP hBmeas hab hbT
    (boundedRepresentative_stronglyMeasurable (μ := μ) (natFiltration hBmeas a) K Z).measurable
    (boundedRepresentative_bound (μ := μ) (natFiltration hBmeas a) K Z hK)

omit [IsProbabilityMeasure μ] in
theorem stepProcess_apply (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K) (t : ℝ≥0) (ω : Ω) :
    (stepProcess (μ := μ) T hBmeas hab hbT Z K hK).val t ω =
      (Ioc a b).indicator
        (fun _ => boundedRepresentative (μ := μ) (natFiltration hBmeas a) K Z ω) t := by
  rw [SimpleProcess.apply_eq]
  change (Set.indicator ({0} : Set ℝ≥0) (fun _ => (0 : ℝ)) t) +
    (Finsupp.single (a, b)
      (boundedRepresentative (μ := μ) (natFiltration hBmeas a) K Z)).sum
      (fun p v => (Ioc p.1 p.2).indicator (fun _ => v ω) t) = _
  rw [Finsupp.sum_single_index (by simp)]
  simp only [Set.indicator_zero, zero_add]

/-- The actual raw predictable L² single-cell class. Correctness hypotheses on
`Z` are used in the following theorems, rather than postulated in this definition. -/
def stepClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  simpleAssembly_T T hBmeas (stepProcess (μ := μ) T hBmeas hab hbT Z K hK)

/-- The elementary class equals the original augmented coefficient for the
ordinary time-times-probability measure. -/
theorem stepClass_ae_eq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : StronglyMeasurable[augFiltration (μ := μ) hBmeas a] Z)
    (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    (stepClass (μ := μ) T hBmeas hab hbT Z K hK : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => (Ioc a b).indicator (fun _ => Z z.2) z.1 := by
  have hraw := boundedRepresentative_ae_eq ((natFiltration hBmeas).le a) hZ hK hbound
  have hcoef :
      (stepClass (μ := μ) T hBmeas hab hbT Z K hK : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure_T T).prod μ]
        Function.uncurry ⇑(stepProcess (μ := μ) T hBmeas hab hbT Z K hK).val :=
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (MemLp.coeFn_toLp
        (memLp_uncurry_trim_T (μ := μ) T hBmeas
          (stepProcess (μ := μ) T hBmeas hab hbT Z K hK).val))
  filter_upwards [hcoef, Measure.quasiMeasurePreserving_snd.ae hraw] with z hc hr
  rw [hc]
  change (stepProcess (μ := μ) T hBmeas hab hbT Z K hK).val z.1 z.2 = _
  rw [stepProcess_apply, hr]

/-- The actual terminal Itô integral of the augmented past factor is its
Brownian-increment product. -/
theorem itoIntegral_stepClass (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T)
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : StronglyMeasurable[augFiltration (μ := μ) hBmeas a] Z)
    (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    (itoIntegralCLM_T hB T hBmeas (stepClass (μ := μ) T hBmeas hab hbT Z K hK) : Ω → ℝ) =ᵐ[μ]
      fun ω => Z ω * (B b ω - B a ω) := by
  rw [stepClass, itoIntegralCLM_T_simpleAssembly_T]
  have hraw := boundedRepresentative_ae_eq ((natFiltration hBmeas).le a) hZ hK hbound
  filter_upwards [
    (memLp_itoSimple hB hBmeas (stepProcess (μ := μ) T hBmeas hab hbT Z K hK).val).coeFn_toLp,
    hraw] with ω hi hr
  refine hi.trans ?_
  have he := itoSimple_stepSP hBmeas hab hbT
    (boundedRepresentative_stronglyMeasurable (μ := μ) (natFiltration hBmeas a) K Z).measurable
    (boundedRepresentative_bound (μ := μ) (natFiltration hBmeas a) K Z hK) ω
  exact he.trans (congrArg (fun z => z * (B b ω - B a ω)) hr)

end ItoPort.AugmentedPastFactor
