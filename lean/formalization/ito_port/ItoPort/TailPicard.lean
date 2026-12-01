/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

The Picard-map contraction and Banach fixed-point packaging below adapt
MathFin/Foundations/SDEExistence.lean, with actual tail-restricted operators
and a remaining-time contraction constant in place of the full horizon.
Modified for Lean 4.34 compatibility, 2026-10-01. See THIRD_PARTY.json.
-/
import MathFin.Foundations.SDEExistence
import MathFin.Foundations.ItoIntegralLocality
import ItoPort.TailItoBounds
import ItoPort.TailDriftBounds

/-!
# Picard fixed points with integration only after a deterministic time

The self-map acts on the existing raw predictable space-time `L²` space over
`[0,T]`. Both coefficient compositions are restricted to `(a,T]` before being
sent through the actual drift and Itô assembly operators. Their bounds give
the contraction constant `(T-a) Lb + sqrt(T-a) Lσ`.

The input `η` is an arbitrary element of this space: it is a forcing term,
not an assertion of a time-constant initial random variable. The result is
an actual, unique fixed point in space-time `L²`. Continuous representatives,
all-time pathwise equations, and global SDE extension require separate bridges.
All fixed-point assertions here concern L² classes. They do not assert
pointwise initial values or an all-time pathwise equation.
-/

noncomputable section

namespace ItoPort.TailPicard

open MeasureTheory ProbabilityTheory Filter
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification MathFin.SDEExistence
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The actual tail-restricted Picard map, with an arbitrary L² forcing term. -/
def tailPicardMap (hB : IsPreBrownianReal B μ) (T a : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η X : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  η + driftProcessAssembled T hBmeas
      (restrictAfterCLM T a hBmeas (lipComp T hBmeas b Lb hb X)) +
    itoProcessAssembled hB T hBmeas hBcont
      (restrictAfterCLM T a hBmeas (lipComp T hBmeas σ Lσ hσ X))

theorem tailPicardMap_sub (hB : IsPreBrownianReal B μ) (T a : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η X Y : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    tailPicardMap hB T a hBmeas hBcont hb hσ η X -
        tailPicardMap hB T a hBmeas hBcont hb hσ η Y =
      driftProcessAssembled T hBmeas (restrictAfterCLM T a hBmeas
        (lipComp T hBmeas b Lb hb X - lipComp T hBmeas b Lb hb Y)) +
      itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas
        (lipComp T hBmeas σ Lσ hσ X - lipComp T hBmeas σ Lσ hσ Y)) := by
  simp only [tailPicardMap, map_sub, itoProcessAssembled_sub]
  abel

/-- The contraction factor depends on the length of the remaining interval. -/
theorem tailPicardMap_contraction (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η X Y : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖tailPicardMap hB T a hBmeas hBcont hb hσ η X -
      tailPicardMap hB T a hBmeas hBcont hb hσ η Y‖ ≤
      (((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ) * ‖X - Y‖ := by
  have hδ : 0 ≤ (T : ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr haT)
  rw [tailPicardMap_sub]
  calc
    ‖driftProcessAssembled T hBmeas (restrictAfterCLM T a hBmeas
        (lipComp T hBmeas b Lb hb X - lipComp T hBmeas b Lb hb Y)) +
      itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas
        (lipComp T hBmeas σ Lσ hσ X - lipComp T hBmeas σ Lσ hσ Y))‖
      ≤ ‖driftProcessAssembled T hBmeas (restrictAfterCLM T a hBmeas
          (lipComp T hBmeas b Lb hb X - lipComp T hBmeas b Lb hb Y))‖ +
        ‖itoProcessAssembled hB T hBmeas hBcont (restrictAfterCLM T a hBmeas
          (lipComp T hBmeas σ Lσ hσ X - lipComp T hBmeas σ Lσ hσ Y))‖ := norm_add_le _ _
    _ ≤ ((T : ℝ) - a) * ‖lipComp T hBmeas b Lb hb X - lipComp T hBmeas b Lb hb Y‖ +
        Real.sqrt ((T : ℝ) - a) *
          ‖lipComp T hBmeas σ Lσ hσ X - lipComp T hBmeas σ Lσ hσ Y‖ :=
      add_le_add
        (TailDriftBounds.driftProcessAssembled_restrictAfter_norm_le T a haT hBmeas _)
        (TailItoBounds.itoProcessAssembled_restrictAfter_norm_le_input
          hB T a haT hBmeas hBcont _)
    _ ≤ ((T : ℝ) - a) * ((Lb : ℝ) * ‖X - Y‖) +
        Real.sqrt ((T : ℝ) - a) * ((Lσ : ℝ) * ‖X - Y‖) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (lipComp_sub_norm_le T hBmeas hb X Y) hδ)
        (mul_le_mul_of_nonneg_left (lipComp_sub_norm_le T hBmeas hσ X Y) (Real.sqrt_nonneg _))
    _ = _ := by ring

theorem tailPicardMap_contractingWith (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1) :
    ContractingWith (Real.toNNReal (((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ))
      (tailPicardMap hB T a hBmeas hBcont hb hσ η) := by
  have hδ : 0 ≤ (T : ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr haT)
  have hc0 : 0 ≤ ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ := by positivity
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hc0, NNReal.coe_one]
    exact hc
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hc0]
    exact tailPicardMap_contraction hB T a haT hBmeas hBcont hb hσ η X Y

/-- The Banach fixed point in raw predictable space-time L². -/
def tailPicardSolution (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  (tailPicardMap_contractingWith hB T a haT hBmeas hBcont hb hσ η hc).fixedPoint _

theorem tailPicardSolution_fixed (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1) :
    tailPicardMap hB T a hBmeas hBcont hb hσ η
        (tailPicardSolution hB T a haT hBmeas hBcont hb hσ η hc) =
      tailPicardSolution hB T a haT hBmeas hBcont hb hσ η hc :=
  (tailPicardMap_contractingWith hB T a haT hBmeas hBcont hb hσ η hc).fixedPoint_isFixedPt

theorem tailPicardSolution_unique (hB : IsPreBrownianReal B μ) (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1)
    {X : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)}
    (hX : tailPicardMap hB T a hBmeas hBcont hb hσ η X = X) :
    X = tailPicardSolution hB T a haT hBmeas hBcont hb hσ η hc :=
  (tailPicardMap_contractingWith hB T a haT hBmeas hBcont hb hσ η hc).fixedPoint_unique hX

theorem tailPicardMap_exists_unique_fixedPoint (hB : IsPreBrownianReal B μ)
    (T a : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    (η : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hc : ((T : ℝ) - a) * Lb + Real.sqrt ((T : ℝ) - a) * Lσ < 1) :
    ∃! X, tailPicardMap hB T a hBmeas hBcont hb hσ η X = X := by
  exact ⟨tailPicardSolution hB T a haT hBmeas hBcont hb hσ η hc,
    tailPicardSolution_fixed hB T a haT hBmeas hBcont hb hσ η hc,
    fun _ hX => tailPicardSolution_unique hB T a haT hBmeas hBcont hb hσ η hc hX⟩

end ItoPort.TailPicard

end
