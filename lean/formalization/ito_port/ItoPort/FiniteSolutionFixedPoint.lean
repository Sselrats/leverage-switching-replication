import ItoPort.FiniteHorizonSolution
import ItoPort.CIRIntegrandL2

/-!
# Every actual finite-horizon solution gives a Picard fixed point

The stored slice L² moments and augmented adapted continuous paths give a
genuine product-L² process. Conditional expectation on the raw predictable
σ-algebra then constructs its raw class. Coefficients and actual drift and
Itô representatives identify that class with its Picard image.

The horizon need not be small. No fixed-point property, product moment bound,
or equality for the raw trimmed measure is assumed. Equality with the actual
state is asserted for the ordinary product measure; equality of two raw L²
classes is transferred to the trim only using their raw measurability.
-/

noncomputable section

namespace ItoPort.FiniteSolutionFixedPoint

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral MathFin.SDEExistence
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {T : ℝ≥0} {hBmeas : ∀ t, Measurable (B t)}
  {b σ : ℝ → ℝ} {x₀ : ℝ}
  (S : FiniteHorizonSolution.Solution (μ := μ) T hBmeas b σ x₀)

/-- Continuous adapted solution paths are predictable in the same augmented filtration. -/
theorem process_stronglyPredictable :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas) S.process :=
  S.adapted.isStronglyPredictable_of_leftContinuous
    (fun ω _ => (S.continuous ω).continuousAt.continuousWithinAt)

/-- The genuine stored slice moments imply actual finite-horizon product L² membership. -/
theorem process_memLp :
    MemLp (Function.uncurry S.process) 2 ((timeMeasure_T T).prod μ) := by
  have hm := (process_stronglyPredictable S).mono
    (augFiltration (μ := μ) hBmeas).predictable_le_prod
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact CIRIntegrandL2.integrable_prod_of_integral_bound (hm.pow 2).measurable
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun t => (S.moments t).1.integrable_sq)
    (Eventually.of_forall fun t => (S.moments t).2)

/-- The concrete raw predictable L² class of the actual state process. -/
def rawState : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas
    (process_stronglyPredictable S) (process_memLp S)

/-- The raw class represents the state for the ordinary product measure. -/
theorem rawState_ae_process :
    ⇑(rawState S) =ᵐ[(timeMeasure_T T).prod μ] Function.uncurry S.process :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas
    (process_stronglyPredictable S) (process_memLp S)

/-- Every Lipschitz composition of the raw state has the actual coefficient as
its ordinary product-a.e. representative. -/
theorem lipComp_rawState_ae {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    ⇑(lipComp T hBmeas f L hf (rawState S)) =ᵐ[(timeMeasure_T T).prod μ]
      fun z => f (S.process z.1 z.2) := by
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (CIRLocalSolution.lipComp_coeFn T hBmeas hf (rawState S)),
    rawState_ae_process S] with z hfz hz
  exact hfz.trans (congrArg f hz)

/-- The stored actual Itô class equals the Lipschitz composition in the raw L² space. -/
theorem diffusion_eq_lipComp {Lσ : ℝ≥0} (hσ : LipschitzWith Lσ σ) :
    S.diffusion = lipComp T hBmeas σ Lσ hσ (rawState S) := by
  apply Lp.ext
  exact ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    (S.coefficient.trans (lipComp_rawState_ae S hσ).symm)

/-- The actual continuous drift representative integrates the solution's drift
coefficient on one common event, including both horizon endpoints. -/
theorem drift_eq_integral {Lb : ℝ≥0} (hb : LipschitzWith Lb b) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      driftContinuousMod T hBmeas (lipComp T hBmeas b Lb hb (rawState S)) t ω =
        ∫ s, b (S.process s ω) ∂timeMeasure_T t := by
  have hslices := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (lipComp_rawState_ae S hb))
  filter_upwards [hslices, CIRLocalSolution.drift_eq_setIntegral_all T hBmeas
    (lipComp T hBmeas b Lb hb (rawState S))] with ω hω hd t ht
  rw [hd t ht]
  apply integral_congr_ae
  exact hω.filter_mono (MeasureTheory.ae_mono
    (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl))

/-- The original common-event equation is precisely the sum of the actual raw
drift and Itô representatives attached to the raw state. -/
theorem process_eq_raw_components {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → S.process t ω = x₀ +
      driftContinuousMod T hBmeas (lipComp T hBmeas b Lb hb (rawState S)) t ω +
      itoContinuousMod T hBmeas (lipComp T hBmeas σ Lσ hσ (rawState S)) t ω := by
  filter_upwards [S.equation, drift_eq_integral S hb] with ω he hd t ht
  rw [hd t ht, ← diffusion_eq_lipComp S hσ]
  exact he t ht

/-- The actual Picard image represents the original state in ordinary product measure. -/
theorem picardMap_ae_process (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    ⇑(picardMap hB T hBmeas hBcont hb hσ (Lp.const 2 _ x₀) (rawState S))
      =ᵐ[(timeMeasure_T T).prod μ] Function.uncurry S.process := by
  let g := lipComp T hBmeas b Lb hb (rawState S)
  let φ := lipComp T hBmeas σ Lσ hσ (rawState S)
  let η : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) := Lp.const 2 _ x₀
  have hrep :
      ⇑(picardMap hB T hBmeas hBcont hb hσ η (rawState S))
        =ᵐ[trimMeasure_T (μ := μ) T hBmeas] fun z =>
          x₀ + driftContinuousMod T hBmeas g z.1 z.2 +
            itoContinuousMod T hBmeas φ z.1 z.2 := by
    filter_upwards [Lp.coeFn_add (η + driftProcessAssembled T hBmeas g)
        (itoProcessAssembled hB T hBmeas hBcont φ),
      Lp.coeFn_add η (driftProcessAssembled T hBmeas g),
      Lp.coeFn_const 2 (trimMeasure_T (μ := μ) T hBmeas) x₀,
      driftProcessAssembled_coeFn T hBmeas g,
      (memLp_itoContinuousMod hB T hBmeas hBcont φ).coeFn_toLp]
      with z h1 h2 hc hd hi
    change (itoProcessAssembled hB T hBmeas hBcont φ) z =
      Function.uncurry (itoContinuousMod T hBmeas φ) z at hi
    change η z = x₀ at hc
    change (η + driftProcessAssembled T hBmeas g +
      itoProcessAssembled hB T hBmeas hBcont φ) z = _
    simp only [h1, h2, hc, hd, hi, Pi.add_apply, Function.uncurry]
  have ht : ∀ᵐ t ∂timeMeasure_T T, t ∈ Ioc (0 : ℝ≥0) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod hrep,
    Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae (process_eq_raw_components S hb hσ)]
    with z hz ht he
  exact hz.trans (he z.1 ht.2).symm

/-- Every actual finite-horizon solution gives a fixed point of the existing
autonomous Picard map. This direction requires no small-horizon condition. -/
theorem rawState_fixed (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    picardMap hB T hBmeas hBcont hb hσ (Lp.const 2 _ x₀) (rawState S) = rawState S := by
  apply Lp.ext
  exact ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    ((picardMap_ae_process S hB hBcont hb hσ).trans (rawState_ae_process S).symm)

end ItoPort.FiniteSolutionFixedPoint
