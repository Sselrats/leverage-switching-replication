/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
The measurable-null-envelope and clamping proofs below adapt
MathFin/Foundations/ItoIntegralProcessLocalMartingaleGeneral.lean.
Modified for Lean 4.34 compatibility, 2026-10-01. See THIRD_PARTY.json.
-/
import ItoPort.CIRLocalSolution
import MathFin.Foundations.ItoIntegralProcessLocalMartingaleGeneral

/-!
# Everywhere-continuous versions of actual finite-horizon solutions

A measurable null envelope repairs the exceptional paths and the process is
constant after its finite horizon. The filtration is enlarged only by
ambient-measurable null sets. Neither completeness nor right-continuity is assumed.

The original predictable L² integrand `φ` is retained, including in the stochastic
integral. Its coefficient identity for the repaired process is asserted under the
ordinary spacetime product measure, not under the original raw predictable trim.
The equation after the horizon is the frozen equation with upper limit `min t T`;
it is not an all-horizon unclipped CIR existence theorem.
-/

noncomputable section

namespace ItoPort.CIRLocalModification

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessContinuousModification MathFin.ItoLocalMartingale
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A genuinely measurable co-null event on which the supplied paths are continuous.
The path-continuity event itself need not be measurable. -/
theorem exists_goodSet (T : ℝ≥0) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) :
    ∃ G : Set Ω, MeasurableSet[nullsAlg mΩ μ] G ∧
      (∀ᵐ ω ∂μ, ω ∈ G) ∧
      ∀ ω ∈ G, ContinuousOn (fun t => U t ω) (Icc 0 T) := by
  obtain ⟨N, hsubN, hNmeas, hNnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hcont)
  refine ⟨Nᶜ, ?_, ?_, ?_⟩
  · exact (MeasurableSpace.measurableSet_generateFrom
      (show N ∈ {s | MeasurableSet[mΩ] s ∧ μ s = 0} from ⟨hNmeas, hNnull⟩)).compl
  · rw [ae_iff]
    have heq : {ω | ¬ω ∈ Nᶜ} = N := by ext ω; simp
    rw [heq]
    exact hNnull
  · intro ω hω
    exact not_not.mp (fun h => hω (hsubN h))

/-- The selected event depends only on the continuity property, not on any equation. -/
def goodSet (T : ℝ≥0) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) : Set Ω :=
  (exists_goodSet T U hcont).choose

theorem goodSet_spec (T : ℝ≥0) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) :
    MeasurableSet[nullsAlg mΩ μ] (goodSet T U hcont) ∧
      (∀ᵐ ω ∂μ, ω ∈ goodSet T U hcont) ∧
      ∀ ω ∈ goodSet T U hcont, ContinuousOn (fun t => U t ω) (Icc 0 T) :=
  (exists_goodSet T U hcont).choose_spec

/-- Repair the exceptional paths by the deterministic initial state and freeze at `T`. -/
def continuousModification (T : ℝ≥0) (x₀ : ℝ) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ goodSet T U hcont then U (min t T) ω else x₀

theorem continuousModification_continuous (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) (ω : Ω) :
    Continuous (fun t => continuousModification T x₀ U hcont t ω) := by
  classical
  by_cases hω : ω ∈ goodSet T U hcont
  · simpa only [continuousModification, ite_eq_left hω, Function.comp_def, id_eq] using
      ((goodSet_spec T U hcont).2.2 ω hω).comp_continuous
        (continuous_id.min continuous_const) (fun t => ⟨bot_le, min_le_right t T⟩)
  · simpa only [continuousModification, ite_eq_right hω] using
      (continuous_const : Continuous (fun _ : ℝ≥0 => x₀))

/-- The agreement uses one event for all times, rather than separate timewise null sets. -/
theorem continuousModification_ae_eq_clamp (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) :
    ∀ᵐ ω ∂μ, ∀ t, continuousModification T x₀ U hcont t ω = U (min t T) ω := by
  filter_upwards [(goodSet_spec T U hcont).2.1] with ω hω t
  simp only [continuousModification, ite_eq_left hω]

theorem continuousModification_zero (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hzero : ∀ ω, U 0 ω = x₀) (ω : Ω) :
    continuousModification T x₀ U hcont 0 ω = x₀ := by
  simp only [continuousModification, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le), hzero,
    ite_self]

theorem continuousModification_frozen (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    {t : ℝ≥0} (ht : T ≤ t) (ω : Ω) :
    continuousModification T x₀ U hcont t ω =
      continuousModification T x₀ U hcont T ω := by
  simp only [continuousModification, min_eq_right ht, min_self]

variable {B : ℝ≥0 → Ω → ℝ}

theorem continuousModification_stronglyAdapted (T : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hU : StronglyAdapted (natFiltration hBmeas) U) :
    StronglyAdapted (augFiltration (μ := μ) hBmeas)
      (continuousModification T x₀ U hcont) := by
  classical
  intro t
  apply StronglyMeasurable.piecewise
    ((le_sup_right : nullsAlg mΩ μ ≤ natFiltration hBmeas t ⊔ nullsAlg mΩ μ)
      _ (goodSet_spec T U hcont).1)
  · exact (hU.stronglyMeasurable_le (min_le_left t T)).mono le_sup_left
  · exact stronglyMeasurable_const

theorem continuousModification_stronglyPredictable (T : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hU : StronglyAdapted (natFiltration hBmeas) U) :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
      (continuousModification T x₀ U hcont) := by
  apply StronglyAdapted.isStronglyPredictable_of_leftContinuous
    (continuousModification_stronglyAdapted T x₀ hBmeas U hcont hU)
  exact fun ω _ =>
    (continuousModification_continuous T x₀ U hcont ω).continuousAt.continuousWithinAt

section Product

variable [SFinite μ]

/-- Agreement on the original horizon under the ordinary product measure. -/
theorem continuousModification_ae_eq_product (T : ℝ≥0) (x₀ : ℝ)
    (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) :
    Function.uncurry (continuousModification T x₀ U hcont)
      =ᵐ[(timeMeasure_T T).prod μ] Function.uncurry U := by
  have ht : ∀ᵐ t ∂timeMeasure_T T, t ∈ Ioc (0 : ℝ≥0) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae
      (continuousModification_ae_eq_clamp T x₀ U hcont)] with z hz heq
  simpa only [Function.uncurry, min_eq_left hz.2] using heq z.1

theorem continuousModification_memLp (T : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (hU : MemLp (Function.uncurry U) 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    MemLp (Function.uncurry (continuousModification T x₀ U hcont)) 2
      ((timeMeasure_T T).prod μ) :=
  (memLp_of_memLp_trim (natFiltration hBmeas).predictable_le_prod hU).ae_eq
    (continuousModification_ae_eq_product T x₀ U hcont).symm

/-- The original raw predictable L² object is unchanged. Only the measure in the
coefficient identity changes, because the repaired paths need not be raw adapted. -/
theorem coefficient_ae_product (T : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (σ : ℝ → ℝ) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (hφ : ⇑φ =ᵐ[trimMeasure_T (μ := μ) T hBmeas] fun z => σ (U z.1 z.2)) :
    ⇑φ =ᵐ[(timeMeasure_T T).prod μ]
      fun z => σ (continuousModification T x₀ U hcont z.1 z.2) := by
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod hφ,
    continuousModification_ae_eq_product T x₀ U hcont] with z hφz hz
  exact hφz.trans (congrArg σ hz.symm)

end Product

/-- Transfer the common-event equation without changing its Itô integrand class.
For times after `T` this is explicitly a frozen equation. -/
theorem continuousModification_integral_equation [IsProbabilityMeasure μ] (T : ℝ≥0) (x₀ : ℝ)
    (hBmeas : ∀ t, Measurable (B t)) (U : ℝ≥0 → Ω → ℝ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T))
    (b : ℝ → ℝ) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (heq : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t, b (U s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas φ t ω) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, continuousModification T x₀ U hcont t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) (min t T),
        b (continuousModification T x₀ U hcont s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas φ (min t T) ω := by
  filter_upwards [continuousModification_ae_eq_clamp T x₀ U hcont, heq] with ω hω heqω t
  rw [hω t, heqω (min t T) (min_le_right t T)]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  change b (U s ω) = b (continuousModification T x₀ U hcont s ω)
  rw [hω s, min_eq_left (hs.2.trans (min_le_right t T))]

section Picard

variable [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
  (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
  (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ)
  (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1)

/-- The concrete repaired version of the actual Picard solution. -/
def process : ℝ≥0 → Ω → ℝ :=
  continuousModification T x₀ (CIRLocalSolution.process hB T hBmeas hBcont hb hσ x₀ hc)
    (CIRLocalSolution.process_continuousOn hB T hBmeas hBcont hb hσ x₀ hc)

theorem process_continuous (ω : Ω) :
    Continuous (fun t => process hB T hBmeas hBcont hb hσ x₀ hc t ω) :=
  continuousModification_continuous T x₀ _ _ ω

theorem process_stronglyAdapted :
    StronglyAdapted (augFiltration (μ := μ) hBmeas)
      (process hB T hBmeas hBcont hb hσ x₀ hc) :=
  continuousModification_stronglyAdapted T x₀ hBmeas _ _
    (CIRLocalSolution.process_stronglyAdapted hB T hBmeas hBcont hb hσ x₀ hc)

theorem process_stronglyPredictable :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
      (process hB T hBmeas hBcont hb hσ x₀ hc) :=
  continuousModification_stronglyPredictable T x₀ hBmeas _ _
    (CIRLocalSolution.process_stronglyAdapted hB T hBmeas hBcont hb hσ x₀ hc)

@[simp] theorem process_zero (ω : Ω) :
    process hB T hBmeas hBcont hb hσ x₀ hc 0 ω = x₀ :=
  continuousModification_zero T x₀ _ _
    (CIRLocalSolution.process_zero hB T hBmeas hBcont hb hσ x₀ hc) ω

theorem process_frozen {t : ℝ≥0} (ht : T ≤ t) (ω : Ω) :
    process hB T hBmeas hBcont hb hσ x₀ hc t ω =
      process hB T hBmeas hBcont hb hσ x₀ hc T ω :=
  continuousModification_frozen T x₀ _ _ ht ω

theorem process_ae_eq_clamp : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
    process hB T hBmeas hBcont hb hσ x₀ hc t ω =
      CIRLocalSolution.process hB T hBmeas hBcont hb hσ x₀ hc (min t T) ω :=
  continuousModification_ae_eq_clamp T x₀ _ _

theorem process_memLp : MemLp
    (Function.uncurry (process hB T hBmeas hBcont hb hσ x₀ hc)) 2
    ((timeMeasure_T T).prod μ) :=
  continuousModification_memLp T x₀ hBmeas _ _
    (CIRLocalSolution.process_memLp hB T hBmeas hBcont hb hσ x₀ hc)

/-- Exactly the old diffusion class, now identified with the repaired coefficient
under ordinary product measure. -/
theorem diffusionClass_ae_product :
    ⇑(CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc)
      =ᵐ[(timeMeasure_T T).prod μ]
      fun z => σ (process hB T hBmeas hBcont hb hσ x₀ hc z.1 z.2) :=
  coefficient_ae_product T x₀ hBmeas _ _ σ _
    (CIRLocalSolution.diffusionClass_ae hB T hBmeas hBcont hb hσ x₀ hc)

/-- One common probability-one event carries the equation at every clamped time. -/
theorem process_integral_equation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
    process hB T hBmeas hBcont hb hσ x₀ hc t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) (min t T),
        b (process hB T hBmeas hBcont hb hσ x₀ hc s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas
        (CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) (min t T) ω :=
  continuousModification_integral_equation T x₀ hBmeas _ _ b _
    (CIRLocalSolution.process_integral_equation hB T hBmeas hBcont hb hσ x₀ hc)

end Picard

/-- Explicit clipped CIR coefficients admit such an everywhere-continuous finite-horizon
solution. The same original raw L² integrand is used in the frozen equation. -/
theorem exists_clipped_solution [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {F a b : ℝ} (hF : 0 < F) (ha : 0 < a) (hab : a ≤ b) (x₀ : ℝ) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ U : ℝ≥0 → Ω → ℝ,
      ∃ φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
      (∀ ω, Continuous (fun t => U t ω)) ∧
      StronglyAdapted (augFiltration (μ := μ) hBmeas) U ∧
      IsStronglyPredictable (augFiltration (μ := μ) hBmeas) U ∧
      (∀ ω, U 0 ω = x₀) ∧
      (∀ t, T ≤ t → ∀ ω, U t ω = U T ω) ∧
      MemLp (Function.uncurry U) 2 ((timeMeasure_T T).prod μ) ∧
      (⇑φ =ᵐ[(timeMeasure_T T).prod μ]
        fun z => CIRLocalCoefficients.clippedDiffusion F a b (U z.1 z.2)) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, U t ω = x₀ +
        (∫ s in Ioc (0 : ℝ≥0) (min t T),
          CIRLocalCoefficients.clippedDrift a b (U s ω) ∂timeMeasure) +
        itoContinuousMod T hBmeas φ (min t T) ω) := by
  obtain ⟨T, hT, hc⟩ :=
    CIRLocalSolution.exists_small_horizon 1 (CIRLocalCoefficients.diffusionConstant F a)
  let hb := CIRLocalCoefficients.clippedDrift_lipschitz a b
  let hσ := CIRLocalCoefficients.clippedDiffusion_lipschitz hF ha hab
  exact ⟨T, hT, process hB T hBmeas hBcont hb hσ x₀ hc,
    CIRLocalSolution.diffusionClass hB T hBmeas hBcont hb hσ x₀ hc,
    process_continuous hB T hBmeas hBcont hb hσ x₀ hc,
    process_stronglyAdapted hB T hBmeas hBcont hb hσ x₀ hc,
    process_stronglyPredictable hB T hBmeas hBcont hb hσ x₀ hc,
    process_zero hB T hBmeas hBcont hb hσ x₀ hc,
    fun _ ht => process_frozen hB T hBmeas hBcont hb hσ x₀ hc ht,
    process_memLp hB T hBmeas hBcont hb hσ x₀ hc,
    diffusionClass_ae_product hB T hBmeas hBcont hb hσ x₀ hc,
    process_integral_equation hB T hBmeas hBcont hb hσ x₀ hc⟩

end ItoPort.CIRLocalModification
