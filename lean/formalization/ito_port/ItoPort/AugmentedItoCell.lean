import ItoPort.AugmentedPastFactor
import MathFin.Foundations.ItoIntegralLocality

/-!
# Bounded augmented past factors multiplying actual Itô increments

An arbitrary raw predictable L² integrand is restricted to `(a,b]` by subtracting
its two deterministic tail restrictions. The existing bounded raw-past locality
theorem then pulls the constructed raw representative of an augmented past
factor through the actual integral.

The resulting coefficient equality is for the ordinary product measure. The
terminal integral is identified with the increment of the actual continuous
Itô modification on one event for the fixed cell, and the product increment has
genuine L² integrability. No stochastic pullthrough identity is assumed.
-/

noncomputable section

namespace ItoPort.AugmentedItoCell

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedPastFactor
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- The actual raw L² class supported on the deterministic cell `(a,b]`. -/
def cellClass (T a b : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  restrictAfterCLM T a hBmeas φ - restrictAfterCLM T b hBmeas φ

theorem cellClass_ae_eq (T a b : ℝ≥0) (hab : a ≤ b)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (cellClass T a b hBmeas φ : ℝ≥0 × Ω → ℝ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      fun z => (Ioc a b).indicator (fun _ => φ z) z.1 := by
  filter_upwards [Lp.coeFn_sub (restrictAfterCLM T a hBmeas φ)
      (restrictAfterCLM T b hBmeas φ),
    coeFn_restrictAfterCLM T a hBmeas φ,
    coeFn_restrictAfterCLM T b hBmeas φ] with z hs ha hb
  change ((restrictAfterCLM T a hBmeas φ - restrictAfterCLM T b hBmeas φ) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) z = _
  rw [hs, Pi.sub_apply, ha, hb]
  by_cases hza : a < z.1
  · by_cases hzb : b < z.1
    · simp [hza, hzb, not_le.mpr hzb]
    · simp [hza, hzb, le_of_not_gt hzb]
  · have hzb : ¬ b < z.1 := fun h => hza (hab.trans_lt h)
    simp [hza, hzb]

theorem cellClass_ae_eq_product (T a b : ℝ≥0) (hab : a ≤ b)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (cellClass T a b hBmeas φ : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => (Ioc a b).indicator (fun _ => φ z) z.1 :=
  ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (cellClass_ae_eq T a b hab hBmeas φ)

theorem cellClass_vanishes_before (T a b : ℝ≥0) (hab : a ≤ b)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas,
      z.1 ≤ a → cellClass T a b hBmeas φ z = 0 := by
  filter_upwards [cellClass_ae_eq T a b hab hBmeas φ] with z hz hza
  rw [hz]
  exact indicator_of_notMem (fun h => (not_lt_of_ge hza) h.1) _

variable [IsProbabilityMeasure μ]

/-- Deterministic restriction and actual Itô linearity identify the cell integral. -/
theorem itoIntegral_cellClass (hB : IsPreBrownianReal B μ)
    (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    itoIntegralCLM_T hB T hBmeas (cellClass T a b hBmeas φ) =
      itoProcessCLM hB T b hBmeas φ - itoProcessCLM hB T a hBmeas φ := by
  rw [cellClass, map_sub,
    itoIntegralCLM_T_restrictAfterCLM hB T a (hab.trans hbT) hBmeas φ,
    itoIntegralCLM_T_restrictAfterCLM hB T b hbT hBmeas φ]
  abel

/-- Multiply the actual cell integrand by the everywhere bounded raw
representative of the augmented past factor. -/
def weightedClass (T a b : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  smulAdaptedCLM T a hBmeas
    (boundedRepresentative (μ := μ) (natFiltration hBmeas a) K Z)
    (boundedRepresentative_stronglyMeasurable (μ := μ) (natFiltration hBmeas a) K Z).measurable
    K (boundedRepresentative_bound (μ := μ) (natFiltration hBmeas a) K Z hK)
    (cellClass T a b hBmeas φ)

/-- Ordinary-product coefficient identity for the original augmented factor. -/
theorem weightedClass_ae_eq_product (T a b : ℝ≥0) (hab : a ≤ b)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : StronglyMeasurable[augFiltration (μ := μ) hBmeas a] Z)
    (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    (weightedClass T a b hBmeas φ Z K hK : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => (Ioc a b).indicator (fun _ => Z z.2 * φ z) z.1 := by
  have hmul :
      (weightedClass T a b hBmeas φ Z K hK : ℝ≥0 × Ω → ℝ) =ᵐ[(timeMeasure_T T).prod μ]
        fun z => boundedRepresentative (μ := μ) (natFiltration hBmeas a) K Z z.2 *
          cellClass T a b hBmeas φ z :=
    ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
      (coeFn_smulAdapted T a hBmeas
        (boundedRepresentative (μ := μ) (natFiltration hBmeas a) K Z)
        (boundedRepresentative_stronglyMeasurable (μ := μ)
          (natFiltration hBmeas a) K Z).measurable
        K (boundedRepresentative_bound (μ := μ) (natFiltration hBmeas a) K Z hK)
        (cellClass T a b hBmeas φ) (cellClass_vanishes_before T a b hab hBmeas φ))
  have hrep := boundedRepresentative_ae_eq ((natFiltration hBmeas).le a) hZ hK hbound
  filter_upwards [hmul, cellClass_ae_eq_product T a b hab hBmeas φ,
    Measure.quasiMeasurePreserving_snd.ae hrep] with z hm hc hr
  rw [hm, hc, hr]
  by_cases hz : z.1 ∈ Ioc a b <;> simp [hz]

/-- The weighted coefficient itself has genuine product-measure L² integrability. -/
theorem weighted_coefficient_memLp (T a b : ℝ≥0) (hab : a ≤ b)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : StronglyMeasurable[augFiltration (μ := μ) hBmeas a] Z)
    (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    MemLp (fun z : ℝ≥0 × Ω => (Ioc a b).indicator (fun _ => Z z.2 * φ z) z.1) 2
      ((timeMeasure_T T).prod μ) :=
  (memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod
    (Lp.memLp (weightedClass T a b hBmeas φ Z K hK))).ae_eq
      (weightedClass_ae_eq_product T a b hab hBmeas φ Z K hK hZ hbound)

/-- Actual bounded-past locality applies after constructing the supported raw cell. -/
theorem itoIntegral_weightedClass (hB : IsPreBrownianReal B μ)
    (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : StronglyMeasurable[augFiltration (μ := μ) hBmeas a] Z)
    (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    (itoIntegralCLM_T hB T hBmeas (weightedClass T a b hBmeas φ Z K hK) : Ω → ℝ) =ᵐ[μ]
      fun ω => Z ω * (itoProcessCLM hB T b hBmeas φ ω - itoProcessCLM hB T a hBmeas φ ω) := by
  have hmul := itoIntegralCLM_T_smulAdapted hB T a hBmeas
    (boundedRepresentative (μ := μ) (natFiltration hBmeas a) K Z)
    (boundedRepresentative_stronglyMeasurable (μ := μ) (natFiltration hBmeas a) K Z).measurable
    K (boundedRepresentative_bound (μ := μ) (natFiltration hBmeas a) K Z hK)
    (cellClass T a b hBmeas φ) (cellClass_vanishes_before T a b hab hBmeas φ)
  have hcell :
      (itoIntegralCLM_T hB T hBmeas (cellClass T a b hBmeas φ) : Ω → ℝ) =ᵐ[μ]
        fun ω => itoProcessCLM hB T b hBmeas φ ω - itoProcessCLM hB T a hBmeas φ ω := by
    rw [itoIntegral_cellClass hB T a b hab hbT hBmeas φ]
    exact Lp.coeFn_sub _ _
  have hrep := boundedRepresentative_ae_eq ((natFiltration hBmeas).le a) hZ hK hbound
  filter_upwards [hmul, hcell, hrep] with ω hm hc hr
  exact hm.trans (by rw [hr, hc])

/-- A single event identifies the actual terminal integral with the two
continuous-modification endpoint values of the original Itô process. -/
theorem itoIntegral_weightedClass_continuousMod (hB : IsPreBrownianReal B μ)
    (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : StronglyMeasurable[augFiltration (μ := μ) hBmeas a] Z)
    (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    (itoIntegralCLM_T hB T hBmeas (weightedClass T a b hBmeas φ Z K hK) : Ω → ℝ) =ᵐ[μ]
      fun ω => Z ω * (itoContinuousMod T hBmeas φ b ω - itoContinuousMod T hBmeas φ a ω) := by
  filter_upwards [itoIntegral_weightedClass hB T a b hab hbT hBmeas φ Z K hK hZ hbound,
    itoContinuousMod_modification hB T hBmeas hBcont φ hbT,
    itoContinuousMod_modification hB T hBmeas hBcont φ (hab.trans hbT)] with ω hi hb ha
  rw [hb, ha]
  exact hi

/-- Genuine L² integrability of the original augmented factor times the
actual continuous Itô increment follows from the actual integral identity. -/
theorem weighted_increment_memLp (hB : IsPreBrownianReal B μ)
    (T a b : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (Z : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hZ : StronglyMeasurable[augFiltration (μ := μ) hBmeas a] Z)
    (hbound : ∀ᵐ ω ∂μ, |Z ω| ≤ K) :
    MemLp (fun ω => Z ω *
      (itoContinuousMod T hBmeas φ b ω - itoContinuousMod T hBmeas φ a ω)) 2 μ :=
  (Lp.memLp (itoIntegralCLM_T hB T hBmeas (weightedClass T a b hBmeas φ Z K hK))).ae_eq
    (itoIntegral_weightedClass_continuousMod hB T a b hab hbT hBmeas hBcont φ Z K hK hZ hbound)

end ItoPort.AugmentedItoCell
