/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
The fixed-point representative argument adapts
MathFin/Foundations/SDEPathwise.lean to tail-restricted operators and an
augmented-predictable forcing path, using ordinary product-a.e. equality.
Modified for Lean 4.34 compatibility, 2026-10-01. See THIRD_PARTY.json.
-/
import ItoPort.TailPicard
import ItoPort.PredictableAugmentation
import ItoPort.AugmentedStoppedIntegrand
import ItoPort.CIRLocalSolution

/-!
# Realizing a tail Picard fixed point with an actual forcing path

The forcing is an augmented-predictable product-L² process, not an assumed
initial random variable. Its raw predictable representative supplies the input
to the actual tail Picard map. Adding the actual drift and Itô representatives
to the supplied forcing gives an augmented-adapted process, with common-event
continuity and a common-event tail integral equation. The coefficient identities
hold in the ordinary time × probability measure.

This is a forcing-path realization. Constructing the forcing from a previous
solution, proving overlap agreement, and extending a CIR solution globally are
separate steps.
-/

noncomputable section

namespace ItoPort.TailLocalSolution

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification MathFin.SDEExistence
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open TailPicard PredictableAugmentation
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
  (η : ℝ≥0 → Ω → ℝ) (hη : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) η)
  (hη2 : MemLp (Function.uncurry η) 2 ((timeMeasure_T T).prod μ))
  (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1)

def fixedPoint : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  tailPicardSolution hB T a haT hBmeas hBcont hb hσ (rawClass T hBmeas hη hη2) hc

def driftClass : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  restrictAfterCLM T a hBmeas
    (lipComp T hBmeas b Lb hb (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc))

def diffusionClass : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  restrictAfterCLM T a hBmeas
    (lipComp T hBmeas σ Lσ hσ (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc))

def process (t : ℝ≥0) (ω : Ω) : ℝ :=
  η t ω + driftContinuousMod T hBmeas (driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc) t ω +
    itoContinuousMod T hBmeas (diffusionClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc) t ω

@[simp] theorem process_zero (ω : Ω) :
    process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc 0 ω = η 0 ω := by
  simp [process]

/-- The actual process represents the fixed point in ordinary product measure. -/
theorem fixedPoint_ae_process :
    ⇑(fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)
      =ᵐ[(timeMeasure_T T).prod μ]
        Function.uncurry (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc) := by
  let g := driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc
  let φ := diffusionClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc
  let ηE := rawClass T hBmeas hη hη2
  have hfix : fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc =
      ηE + driftProcessAssembled T hBmeas g + itoProcessAssembled hB T hBmeas hBcont φ :=
    (tailPicardSolution_fixed hB T a haT hBmeas hBcont hb hσ ηE hc).symm
  have hrep : ⇑(fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)
      =ᵐ[trimMeasure_T (μ := μ) T hBmeas] fun z =>
      ηE z + driftContinuousMod T hBmeas g z.1 z.2 + itoContinuousMod T hBmeas φ z.1 z.2 := by
    filter_upwards [Lp.coeFn_add (ηE + driftProcessAssembled T hBmeas g)
        (itoProcessAssembled hB T hBmeas hBcont φ),
      Lp.coeFn_add ηE (driftProcessAssembled T hBmeas g),
      driftProcessAssembled_coeFn T hBmeas g,
      (memLp_itoContinuousMod hB T hBmeas hBcont φ).coeFn_toLp] with z h1 h2 hd hi
    change (itoProcessAssembled hB T hBmeas hBcont φ) z =
      Function.uncurry (itoContinuousMod T hBmeas φ) z at hi
    conv_lhs => rw [hfix]
    simp only [h1, h2, hd, hi, Pi.add_apply, Function.uncurry]
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod hrep,
    rawClass_ae_eq T hBmeas hη hη2] with z hz hηz
  exact hz.trans (congrArg (fun v => v + driftContinuousMod T hBmeas g z.1 z.2 +
    itoContinuousMod T hBmeas φ z.1 z.2) hηz)

theorem process_stronglyPredictable :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
      (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc) := by
  exact (hη.add ((driftContinuousMod_isStronglyPredictable T hBmeas
    (driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)).mono
      (AugmentedStoppedIntegrand.raw_predictable_le_aug hBmeas))).add
    ((itoContinuousMod_isStronglyPredictable hB T hBmeas hBcont
      (diffusionClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)).mono
        (AugmentedStoppedIntegrand.raw_predictable_le_aug hBmeas))

theorem process_stronglyAdapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas)
      (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc) :=
  (process_stronglyPredictable hB T a haT hBmeas hBcont hb hσ η hη hη2 hc).stronglyAdapted

theorem process_continuousOn
    (hηcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => η t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂μ, ContinuousOn
      (fun t => process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc t ω) (Icc 0 T) := by
  filter_upwards [hηcont,
    CIRLocalSolution.drift_continuousOn T hBmeas
      (driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc),
    itoContinuousMod_continuousOn hB T hBmeas hBcont
      (diffusionClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)] with ω hηω hd hi
  exact (hηω.add hd).add hi

theorem process_memLp :
    MemLp (Function.uncurry (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)) 2
      ((timeMeasure_T T).prod μ) :=
  (memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod (Lp.memLp _)).ae_eq
    (fixedPoint_ae_process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)

theorem driftClass_ae :
    ⇑(driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)
      =ᵐ[(timeMeasure_T T).prod μ] fun z => if a < z.1 then
        b (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc z.1 z.2) else 0 := by
  have hr := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (coeFn_restrictAfterCLM T a hBmeas
      (lipComp T hBmeas b Lb hb (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)))
  have hb' := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (CIRLocalSolution.lipComp_coeFn T hBmeas hb
      (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc))
  filter_upwards [hr, hb', fixedPoint_ae_process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc]
    with z hr hb' hz
  exact hr.trans (by rw [hb', hz]; rfl)

theorem diffusionClass_ae :
    ⇑(diffusionClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)
      =ᵐ[(timeMeasure_T T).prod μ] fun z => if a < z.1 then
        σ (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc z.1 z.2) else 0 := by
  have hr := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (coeFn_restrictAfterCLM T a hBmeas
      (lipComp T hBmeas σ Lσ hσ (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)))
  have hσ' := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (CIRLocalSolution.lipComp_coeFn T hBmeas hσ
      (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc))
  filter_upwards [hr, hσ', fixedPoint_ae_process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc]
    with z hr hσ' hz
  exact hr.trans (by rw [hσ', hz]; rfl)

/-- All horizon times satisfy the genuine tail equation on one common event. -/
theorem process_integral_equation :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc t ω = η t ω +
      (∫ s in Ioc (0 : ℝ≥0) t, if a < s then
        b (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc s ω) else 0 ∂timeMeasure) +
      itoContinuousMod T hBmeas
        (diffusionClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc) t ω := by
  have hslice := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (driftClass_ae hB T a haT hBmeas hBcont hb hσ η hη hη2 hc))
  filter_upwards [hslice, CIRLocalSolution.drift_eq_setIntegral_all T hBmeas
    (driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc)] with ω hω hd
  intro t ht
  have heq : (∫ s in Ioc (0 : ℝ≥0) t,
      ⇑(driftClass hB T a haT hBmeas hBcont hb hσ η hη hη2 hc) (s, ω) ∂timeMeasure) =
      ∫ s in Ioc (0 : ℝ≥0) t, if a < s then
        b (process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc s ω) else 0 ∂timeMeasure := by
    apply integral_congr_ae
    exact hω.filter_mono (MeasureTheory.ae_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl))
  change η t ω + driftContinuousMod T hBmeas _ t ω + _ = _
  rw [hd t ht, heq]

/-- The new process leaves the supplied forcing unchanged throughout the old
time interval, on one common event including both endpoints. -/
theorem process_eq_forcing_before :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      process hB T a haT hBmeas hBcont hb hσ η hη hη2 hc t ω = η t ω := by
  have hd := TailDriftBounds.driftContinuousMod_restrictAfter_eq_zero_before T a haT hBmeas
    (lipComp T hBmeas b Lb hb (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc))
  have hi := TailItoBounds.itoContinuousMod_restrictAfter_zero_before hB T a haT hBmeas hBcont
    (lipComp T hBmeas σ Lσ hσ (fixedPoint hB T a haT hBmeas hBcont hb hσ η hη hη2 hc))
  filter_upwards [hd, hi] with ω hd hi t ht
  simp only [process, driftClass, diffusionClass, hd t ht, hi t ht, add_zero]

end ItoPort.TailLocalSolution
