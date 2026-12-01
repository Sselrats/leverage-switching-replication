import ItoPort.HorizonExtension

/-!
# Coefficient identities across two finite absolute-time horizons

The actual zero extension in `HorizonExtension` is combined with a tail
integrand. Restriction of the ordinary larger product measure to `(0,a] × Ω`
recovers the smaller product measure, so an ordinary product-a.e. coefficient
identity on the old horizon extends to a prefix-indicator identity. A common
event of agreement of the old and new paths then identifies the sum of the
two actual raw L² classes with the new coefficient.

All coefficient identities below use the ordinary time × probability measure.
No assertion that the paths themselves are raw predictable is needed, and
no product-a.e. identity is evaluated at a random or exceptional fixed time.
This is an integrand gluing theorem, not an existence theorem for an SDE.
The module calls the frozen `HorizonExtension` construction; no external
Itô-formula or SDE-existence proof is copied here.
-/

noncomputable section

namespace ItoPort.HorizonCoefficientGluing

open MeasureTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open HorizonExtension
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Product

variable [SFinite μ]

/-- The exact ordinary-product counterpart of `trim_restrict_band`. -/
theorem product_restrict_band (a T : ℝ≥0) (haT : a ≤ T) :
    ((timeMeasure_T T).prod μ).restrict (band a) = (timeMeasure_T a).prod μ := by
  unfold band timeMeasure_T
  rw [Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict_of_subset
      (Set.prod_mono (Set.Ioc_subset_Ioc le_rfl haT) Set.Subset.rfl),
    Measure.restrict_prod_eq_prod_univ]

/-- The larger measure does not itself inherit the small-horizon a.e. identity;
the prefix indicators are essential. -/
theorem indicator_congr_small (a T : ℝ≥0) (haT : a ≤ T)
    {f g : ℝ≥0 × Ω → ℝ}
    (hfg : f =ᵐ[(timeMeasure_T a).prod μ] g) :
    (band a).indicator f =ᵐ[(timeMeasure_T T).prod μ] (band a).indicator g := by
  have hr : f =ᵐ[((timeMeasure_T T).prod μ).restrict (band a)] g := by
    rwa [product_restrict_band a T haT]
  exact (ae_eq_restrict_iff_indicator_ae_eq
    (measurableSet_Ioc.prod MeasurableSet.univ)).mp hr

/-- Common-event prefix agreement can be used on the ordinary larger product.
There is no need for a raw-predictable representative of either path. -/
theorem prefix_agreement_ae_product (a T : ℝ≥0) (X U : ℝ≥0 → Ω → ℝ)
    (hmatch : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → U t ω = X t ω) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ≤ a → U z.1 z.2 = X z.1 z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hmatch] with z hz
  exact hz z.1

end Product

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- Ordinary product-a.e. coefficients of the genuine zero extension. The
original-horizon identity remains an input, rather than an assumed large-
horizon identity for the arbitrary representative of the old L² class. -/
theorem zeroExtend_coefficient_ae_product (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas))
    (σ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ)
    (hφ : ⇑φ =ᵐ[(timeMeasure_T a).prod μ] fun z => σ (X z.1 z.2)) :
    ⇑(zeroExtend a T haT hBmeas φ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => if z.1 ≤ a then σ (X z.1 z.2) else 0 := by
  have he := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (zeroExtend_coeFn a T haT hBmeas φ)
  have hi := indicator_congr_small a T haT hφ
  have ht : ∀ᵐ t ∂timeMeasure_T T, t ∈ Ioc (0 : ℝ≥0) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [he, hi, Measure.quasiMeasurePreserving_fst.ae ht] with z he hi ht
  rw [he, hi]
  by_cases hza : z.1 ≤ a
  · rw [ite_eq_left hza]
    exact Set.indicator_of_mem (show z ∈ band a from ⟨⟨ht.1, hza⟩, Set.mem_univ _⟩) _
  · rw [ite_eq_right hza]
    exact Set.indicator_of_notMem (fun h => hza h.1.2) _

/-- Old and tail raw L² classes genuinely represent the coefficient of the
continued path when added in the larger-horizon space. The endpoint `a`
belongs to the old interval, consistently with the strict tail mask. -/
theorem glued_coefficient_ae_product (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas))
    (ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (σ : ℝ → ℝ) (X U : ℝ≥0 → Ω → ℝ)
    (hφ : ⇑φ =ᵐ[(timeMeasure_T a).prod μ] fun z => σ (X z.1 z.2))
    (hψ : ⇑ψ =ᵐ[(timeMeasure_T T).prod μ]
      fun z => if a < z.1 then σ (U z.1 z.2) else 0)
    (hmatch : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → U t ω = X t ω) :
    ⇑(zeroExtend a T haT hBmeas φ + ψ) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => σ (U z.1 z.2) := by
  have hadd := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (Lp.coeFn_add (zeroExtend a T haT hBmeas φ) ψ)
  filter_upwards [hadd, zeroExtend_coefficient_ae_product a T haT hBmeas φ σ X hφ,
    hψ, prefix_agreement_ae_product a T X U hmatch] with z hadd hφz hψz hm
  rw [hadd, Pi.add_apply, hφz, hψz]
  by_cases hza : z.1 ≤ a
  · rw [ite_eq_left hza, ite_eq_right (not_lt.mpr hza), add_zero, hm hza]
  · rw [ite_eq_right hza, ite_eq_left (lt_of_not_ge hza), zero_add]

end ItoPort.HorizonCoefficientGluing
