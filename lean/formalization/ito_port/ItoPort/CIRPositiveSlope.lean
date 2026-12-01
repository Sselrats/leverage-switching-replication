import ItoPort.CIRVerification

/-!
# Predictable bias slopes on the strictly positive state space

A bias slope need only be continuous on `(0,∞)`. Its zero extension outside
that set is Borel measurable, even if it has no limit at zero. Composing that
extension with a predictable state/label gives a predictable noise integrand.
On almost-surely positive states it agrees with the literal bias slope.

For merely almost-sure positivity, equality with the original slope is stated
for the ordinary product measure, not silently upgraded to the raw predictable
trim. The constructed L² class uses the predictable zero extension.
-/

noncomputable section

namespace ItoPort.CIRPositiveSlope

open MeasureTheory Set Filter
open MathFin.ItoIntegralCLM MathFin.ItoIntegralL2
open CIRPredictable
open scoped NNReal ENNReal

def positiveExtension (f : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then f x else 0

theorem positiveExtension_measurable {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) : Measurable (positiveExtension f) := by
  classical
  have hm := hf.measurable_piecewise
    (continuousOn_const (s := (Ioi (0 : ℝ))ᶜ) (c := (0 : ℝ))) measurableSet_Ioi
  convert hm using 1
  funext x
  simp [positiveExtension, Set.piecewise]

theorem positiveExtension_eq {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    positiveExtension f x = f x := ite_eq_left hx

theorem positiveExtension_abs_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x, 0 < x → |f x| ≤ K) (x : ℝ) : |positiveExtension f x| ≤ K := by
  unfold positiveExtension
  split_ifs with hx
  · exact hf x hx
  · simpa using hK

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {n : ℕ} {X : ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ω → Fin n}

/-- The Borel extension works with predictable processes directly; global
path continuity or slope continuity at the origin is unnecessary. -/
theorem selectedSlope_stronglyPredictable (slope : Fin n → ℝ → ℝ)
    (hslope : ∀ i, ContinuousOn (slope i) (Ioi 0))
    (hA : IsStronglyPredictable 𝓕 A) (hX : IsStronglyPredictable 𝓕 X) :
    IsStronglyPredictable 𝓕 (selectedSlope (fun i => positiveExtension (slope i)) A X) := by
  have hs : Measurable (fun z : Fin n × ℝ => positiveExtension (slope z.1) z.2) :=
    measurable_from_prod_countable_right (fun i => positiveExtension_measurable (hslope i))
  exact (hs.comp (hA.measurable.prodMk hX.measurable)).stronglyMeasurable

theorem selectedSlope_eq (slope : Fin n → ℝ → ℝ) {t : ℝ≥0} {ω : Ω}
    (hx : 0 < X t ω) :
    selectedSlope (fun i => positiveExtension (slope i)) A X t ω =
      selectedSlope slope A X t ω := positiveExtension_eq hx

/-- With pointwise positivity, the literal slope evaluation is predictable. -/
theorem literal_selectedSlope_stronglyPredictable (slope : Fin n → ℝ → ℝ)
    (hslope : ∀ i, ContinuousOn (slope i) (Ioi 0))
    (hA : IsStronglyPredictable 𝓕 A) (hX : IsStronglyPredictable 𝓕 X)
    (hx : ∀ t ω, 0 < X t ω) : IsStronglyPredictable 𝓕 (selectedSlope slope A X) := by
  have he : selectedSlope (fun i => positiveExtension (slope i)) A X =
      selectedSlope slope A X := funext fun t => funext fun ω => selectedSlope_eq slope (hx t ω)
  rw [← he]
  exact selectedSlope_stronglyPredictable slope hslope hA hX

theorem selectedSlope_abs_le (slope : Fin n → ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ i x, 0 < x → |slope i x| ≤ K) (t : ℝ≥0) (ω : Ω) :
    |selectedSlope (fun i => positiveExtension (slope i)) A X t ω| ≤ K :=
  positiveExtension_abs_le hK (hb (A t ω)) (X t ω)

variable {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- For almost-surely positive states, the predictable noise is the actual
bias-slope noise outside a product-null set. -/
theorem diffusionIntegrand_ae (F : ℝ) (T : ℝ≥0) (slope : Fin n → ℝ → ℝ)
    (hx : ∀ᵐ z ∂(timeMeasure_T T).prod μ, 0 < X z.1 z.2) :
    Function.uncurry (diffusionIntegrand F
      (selectedSlope (fun i => positiveExtension (slope i)) A X) X)
      =ᵐ[(timeMeasure_T T).prod μ]
        Function.uncurry (diffusionIntegrand F (selectedSlope slope A X) X) := by
  filter_upwards [hx] with z hz
  exact congrArg (fun h => h * Real.sqrt (2 * X z.1 z.2 / F)) (selectedSlope_eq slope hz)

/-- The actual Itô domain class can therefore use positive-domain bias slopes
without assuming any extension of their continuity to zero. -/
theorem slopeNoise_memLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {F K : ℝ} (hF : 0 < F) (hK : 0 ≤ K) (slope : Fin n → ℝ → ℝ)
    (hslope : ∀ i, ContinuousOn (slope i) (Ioi 0))
    (hb : ∀ i x, 0 < x → |slope i x| ≤ K)
    (hA : IsStronglyPredictable (natFiltration hBmeas) A)
    (hX : IsStronglyPredictable (natFiltration hBmeas) X)
    (hXi : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (hx : ∀ᵐ z ∂(timeMeasure_T T).prod μ, 0 < X z.1 z.2) :
    MemLp (Function.uncurry (diffusionIntegrand F
      (selectedSlope (fun i => positiveExtension (slope i)) A X) X)) 2
      (trimMeasure_T (μ := μ) T hBmeas) := by
  apply CIRVerification.integrand_memLp T hBmeas hF hK hX
    (selectedSlope_stronglyPredictable slope hslope hA hX) hXi
  · exact hx.mono (fun _ hz => hz.le)
  · exact Eventually.of_forall fun z => selectedSlope_abs_le slope hK hb z.1 z.2

end ItoPort.CIRPositiveSlope
