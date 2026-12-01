/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
The adaptedness and equation-transfer arguments adapt
ItoPort/CIRLocalModification.lean, which in turn adapts
MathFin/Foundations/ItoIntegralProcessLocalMartingaleGeneral.lean.
Modified for Lean 4.34 compatibility, 2026-10-01. See THIRD_PARTY.json.
-/
import ItoPort.CIRLocalModification

/-!
# Repairing paths within the existing measurable-null augmentation

The existing `CIRLocalModification.continuousModification` also preserves
adaptedness when the input is already adapted to `augFiltration`. Its null
exception belongs to that same filtration: no additional augmentation or
right-continuity hypothesis is used.

This module transfers genuine slice Lp properties, moments, coefficient
identities, and common-event tail equations through that repair. It does not
derive uniform slice moments from product L², or assert existence of a global
SDE solution. The equation theorem is explicitly a preservation theorem;
the original equation must be established independently. After the supplied
horizon all paths and the resulting equation are clamped at that horizon.
-/

noncomputable section

namespace ItoPort.AugmentedPathRepair

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification MathFin.ItoLocalMartingale
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open CIRLocalModification
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- The measurable-null repair stays in the same augmented filtration. -/
theorem continuousModification_stronglyAdapted (T : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hU : StronglyAdapted (augFiltration (μ := μ) hBmeas) U) :
    StronglyAdapted (augFiltration (μ := μ) hBmeas)
      (continuousModification T x₀ U hcont) := by
  classical
  intro t
  apply StronglyMeasurable.piecewise
    ((le_sup_right : nullsAlg mΩ μ ≤ natFiltration hBmeas t ⊔ nullsAlg mΩ μ)
      _ (goodSet_spec T U hcont).1)
  · exact hU.stronglyMeasurable_le (min_le_left t T)
  · exact stronglyMeasurable_const

theorem continuousModification_stronglyPredictable (T : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hU : StronglyAdapted (augFiltration (μ := μ) hBmeas) U) :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
      (continuousModification T x₀ U hcont) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (continuousModification_stronglyAdapted T x₀ hBmeas U hcont hU)
  exact fun ω _ =>
    (continuousModification_continuous T x₀ U hcont ω).continuousAt.continuousWithinAt

/-- A common event gives equality at every original-horizon time. -/
theorem continuousModification_ae_eq_on_horizon (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → continuousModification T x₀ U hcont t ω = U t ω := by
  filter_upwards [continuousModification_ae_eq_clamp T x₀ U hcont] with ω hω t ht
  simpa only [min_eq_left ht] using hω t

/-- Fixed-time evaluation is justified by common-event equality, not by
evaluation of an arbitrary product-a.e. representative. -/
theorem continuousModification_ae_eq_at (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) (t : ℝ≥0) :
    continuousModification T x₀ U hcont t =ᵐ[μ] U (min t T) := by
  filter_upwards [continuousModification_ae_eq_clamp T x₀ U hcont] with ω hω using hω t

theorem continuousModification_memLp_at (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (t : ℝ≥0) {p : ℝ≥0∞} (hU : MemLp (U (min t T)) p μ) :
    MemLp (continuousModification T x₀ U hcont t) p μ :=
  hU.ae_eq (continuousModification_ae_eq_at T x₀ U hcont t).symm

theorem continuousModification_integral_sq_eq (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) (t : ℝ≥0) :
    (∫ ω, (continuousModification T x₀ U hcont t ω) ^ 2 ∂μ) =
      ∫ ω, (U (min t T) ω) ^ 2 ∂μ := by
  apply integral_congr_ae
  filter_upwards [continuousModification_ae_eq_at T x₀ U hcont t] with ω hω
  rw [hω]

/-- Slice integrability and its moment bound are retained together; neither
is inferred from a bound on a possibly nonintegrable real integral. -/
theorem continuousModification_uniform_second_moment (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) {C : ℝ}
    (hslice : ∀ s : ℝ≥0, s ≤ T → MemLp (U s) 2 μ)
    (hbound : ∀ s : ℝ≥0, s ≤ T → (∫ ω, (U s ω) ^ 2 ∂μ) ≤ C) :
    ∀ t : ℝ≥0, MemLp (continuousModification T x₀ U hcont t) 2 μ ∧
      (∫ ω, (continuousModification T x₀ U hcont t ω) ^ 2 ∂μ) ≤ C := by
  intro t
  refine ⟨continuousModification_memLp_at T x₀ U hcont t
    (hslice (min t T) (min_le_right t T)), ?_⟩
  rw [continuousModification_integral_sq_eq]
  exact hbound (min t T) (min_le_right t T)

section Product

variable [SFinite μ]

/-- This transfer starts with product Lp, so it also applies to an augmented
process that has not been asserted raw-predictably measurable. -/
theorem continuousModification_memLp_product (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) {p : ℝ≥0∞}
    (hU : MemLp (Function.uncurry U) p ((timeMeasure_T T).prod μ)) :
    MemLp (Function.uncurry (continuousModification T x₀ U hcont)) p
      ((timeMeasure_T T).prod μ) :=
  hU.ae_eq (continuousModification_ae_eq_product T x₀ U hcont).symm

/-- Ordinary product-a.e. coefficient transfer allows time dependence and
tail masks, and does not change the represented integrand. -/
theorem coefficient_ae_product (T : ℝ≥0) (x₀ : ℝ) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (f : ℝ≥0 → ℝ → ℝ) (Y : ℝ≥0 × Ω → ℝ)
    (hY : Y =ᵐ[(timeMeasure_T T).prod μ] fun z => f z.1 (U z.1 z.2)) :
    Y =ᵐ[(timeMeasure_T T).prod μ]
      fun z => f z.1 (continuousModification T x₀ U hcont z.1 z.2) := by
  filter_upwards [hY, continuousModification_ae_eq_product T x₀ U hcont] with z hYz hz
  exact hYz.trans (congrArg (f z.1) hz.symm)

end Product

/-- A previously established common-event past agreement survives repair. -/
theorem continuousModification_eq_forcing_before (T a : ℝ≥0) (haT : a ≤ T)
    (x₀ : ℝ) (U η : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a → U t ω = η t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      continuousModification T x₀ U hcont t ω = η t ω := by
  filter_upwards [continuousModification_ae_eq_on_horizon T x₀ U hcont, heq]
    with ω hω heqω t ht
  exact (hω t (ht.trans haT)).trans (heqω t ht)

/-- Preservation of an independently proved tail equation on one common
event, retaining the actual raw Itô integrand class. All terms after `T` are
explicitly evaluated at the clamped time. -/
theorem continuousModification_tail_integral_equation [IsProbabilityMeasure μ]
    (T a : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U η : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (b : ℝ → ℝ) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = η t ω +
      (∫ s in Ioc (0 : ℝ≥0) t, if a < s then b (U s ω) else 0 ∂timeMeasure) +
      itoContinuousMod T hBmeas φ t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, continuousModification T x₀ U hcont t ω = η (min t T) ω +
      (∫ s in Ioc (0 : ℝ≥0) (min t T),
        if a < s then b (continuousModification T x₀ U hcont s ω) else 0 ∂timeMeasure) +
      itoContinuousMod T hBmeas φ (min t T) ω := by
  filter_upwards [continuousModification_ae_eq_clamp T x₀ U hcont, heq] with ω hω heqω t
  rw [hω t, heqω (min t T) (min_le_right t T)]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change (if a < s then b (U s ω) else 0) =
    (if a < s then b (continuousModification T x₀ U hcont s ω) else 0)
  rw [hω s, min_eq_left (hs.2.trans (min_le_right t T))]

end ItoPort.AugmentedPathRepair
