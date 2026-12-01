/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

Modified and extended for the CIR formalization, 2026-10-20. See THIRD_PARTY.json.

The density-transfer proof of `itoProcessCLM_eq_condExpL2` is adapted from
MathFin/Foundations/ItoIntegralProcessGeneral.lean, upstream SHA256
8e10f19a62a5aac4492a07acb58fbcfa5ec388691d4ed7da5f55195cfb6fc773.
It now projects onto an arbitrary filtration making the driver filtered
Brownian; its elementary conditional-expectation input is proved here from
the actual increment independence in FilteredBrownianBridge.
-/
import ItoPort.FilteredBrownianBridge
import ItoPort.HorizonExtension

/-!
# Existing Itô integrals in an arbitrary Brownian filtration

The integrands remain in the port's actual natural-predictable L² space and
the integral is the existing constructed operator. We prove that its
conditional martingale identity holds in every filtration with respect to
which its driver is filtered Brownian. This permits later switching at
stopping times of that larger filtration without introducing a new integral
operator or assuming the desired martingale conclusion.
-/

noncomputable section

namespace ItoPort.FilteredItoMartingale

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoIntegralProcess
open MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ)

include hB

/-- The actual terminal simple integral projects to the actual truncated
simple integral in the supplied Brownian filtration. -/
theorem condExp_itoSimple_eq (t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (V : SimpleProcess ℝ (natFiltration hBmeas)) :
    μ[itoSimple hBmeas V | 𝓕 t] =ᵐ[μ] itoSimpleProcess hBmeas V t := by
  have hφ (p : ℝ≥0 × ℝ≥0) : StronglyMeasurable[𝓕 p.1] (V.value p) :=
    ((V.measurable_value p).stronglyMeasurable).mono
      (FilteredBrownianBridge.natural_le hB hBmeas p.1)
  have hint (p : ℝ≥0 × ℝ≥0) :
      Integrable (V.value p * (B p.2 - B p.1)) μ :=
    FilteredBrownianBridge.integrable_bounded_mul_increment hB (hφ p)
      (ae_of_all _ (V.value_le_valueBound p))
  have hterm : ∀ᵐ ω ∂μ, ∀ p ∈ V.value.support,
      μ[(V.value p * (B p.2 - B p.1)) | 𝓕 t] ω =
        (V.value p * (B (min p.2 t) - B (min p.1 t))) ω :=
    (eventually_all_finset V.value.support).mpr fun p hp =>
      FilteredBrownianBridge.condExp_bounded_mul_increment_clamp hB
        (V.le_of_mem_support_value p hp) t (hφ p)
        (ae_of_all _ (V.value_le_valueBound p))
  have hsum := condExp_finsetSum (s := V.value.support) (fun p _ => hint p) (𝓕 t)
  have hsimple : itoSimple hBmeas V =
      ∑ p ∈ V.value.support, V.value p * (B p.2 - B p.1) := by
    ext ω
    simp only [itoSimple_apply, Finsupp.sum, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply]
  rw [hsimple]
  filter_upwards [hsum, hterm] with ω hs ht
  rw [hs]
  simp only [Finset.sum_apply, itoSimpleProcess_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun p hp => ht p hp

/-- The finite sum that defines the simple integral is a genuine martingale
in the larger filtration. -/
theorem itoSimpleProcess_martingale (hBmeas : ∀ u, Measurable (B u))
    (V : SimpleProcess ℝ (natFiltration hBmeas)) :
    Martingale (itoSimpleProcess hBmeas V) 𝓕 μ := by
  refine ⟨fun t => (itoSimpleProcess_adaptedAt hBmeas V t).stronglyMeasurable.mono
    (FilteredBrownianBridge.natural_le hB hBmeas t), fun i j hij => ?_⟩
  exact (condExp_congr_ae (condExp_itoSimple_eq hB j hBmeas V).symm).trans
    ((condExp_condExp_of_le (𝓕.mono hij) (𝓕.le j)).trans
      (condExp_itoSimple_eq hB i hBmeas V))

/-- The already constructed L² process is the conditional projection of its
already constructed terminal value onto the larger filtration. -/
theorem itoProcessCLM_eq_condExpL2 (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    itoProcessCLM hB.toIsPreBrownianReal T t hBmeas φ =
      (condExpL2 ℝ ℝ (𝓕.le t)
        (itoIntegralCLM_T hB.toIsPreBrownianReal T hBmeas φ) : Lp ℝ 2 μ) := by
  have hcont : Continuous fun ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) =>
      (condExpL2 ℝ ℝ (𝓕.le t)
        (itoIntegralCLM_T hB.toIsPreBrownianReal T hBmeas ψ) : Lp ℝ 2 μ) :=
    (continuous_subtype_val.comp (condExpL2 ℝ ℝ (𝓕.le t)).continuous).comp
      (itoIntegralCLM_T hB.toIsPreBrownianReal T hBmeas).continuous
  refine congrFun (DenseRange.equalizer (simpleAssembly_T_denseRange (μ := μ) T hBmeas)
    (itoProcessCLM hB.toIsPreBrownianReal T t hBmeas).continuous hcont
    (funext fun V => ?_)) φ
  simp only [Function.comp_apply]
  rw [itoProcessCLM_simpleAssembly_T, itoIntegralCLM_T_simpleAssembly_T]
  refine Lp.ext ?_
  simp only [itoSimpleProcessLp, itoSimpleLp]
  filter_upwards [(memLp_itoSimpleProcess hB.toIsPreBrownianReal hBmeas V.val t).coeFn_toLp,
    (memLp_itoSimple hB.toIsPreBrownianReal hBmeas V.val).condExpL2_ae_eq_condExp
      (𝕜 := ℝ) (𝓕.le t),
    condExp_itoSimple_eq hB t hBmeas V.val] with ω hω1 hω2 hω3
  rw [hω1, ← hω3, hω2]

/-- A function-level conditional-expectation bridge for the existing L² integral. -/
theorem itoProcessCLM_ae_eq_condExp (T t : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    (itoProcessCLM hB.toIsPreBrownianReal T t hBmeas φ : Ω → ℝ) =ᵐ[μ]
      μ[(itoIntegralCLM_T hB.toIsPreBrownianReal T hBmeas φ : Ω → ℝ) | 𝓕 t] := by
  rw [itoProcessCLM_eq_condExpL2 hB]
  have he := (Lp.memLp (itoIntegralCLM_T hB.toIsPreBrownianReal T hBmeas φ)).condExpL2_ae_eq_condExp
    (𝕜 := ℝ) (𝓕.le t)
  rwa [Lp.toLp_coeFn] at he

/-- The actual general-integrand Itô process has the martingale conditional
identity for every pair of times in the larger filtration. -/
theorem itoProcessCLM_condExp (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) {i j : ℝ≥0} (hij : i ≤ j) :
    μ[(itoProcessCLM hB.toIsPreBrownianReal T j hBmeas φ : Ω → ℝ) | 𝓕 i] =ᵐ[μ]
      (itoProcessCLM hB.toIsPreBrownianReal T i hBmeas φ : Ω → ℝ) := by
  exact (condExp_congr_ae (itoProcessCLM_ae_eq_condExp hB T j hBmeas φ)).trans
    ((condExp_condExp_of_le (𝓕.mono hij) (𝓕.le j)).trans
      (itoProcessCLM_ae_eq_condExp hB T i hBmeas φ).symm)

/-- Any genuinely adapted modification of the actual L² process is a genuine
martingale, not just a collection of L² equivalence classes. -/
theorem martingale_of_modification (T : ℝ≥0) (hBmeas : ∀ u, Measurable (B u))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hmod : ∀ t, X t =ᵐ[μ]
      (itoProcessCLM hB.toIsPreBrownianReal T t hBmeas φ : Ω → ℝ)) :
    Martingale X 𝓕 μ := by
  refine ⟨hX, fun i j hij => ?_⟩
  exact (condExp_congr_ae (hmod j)).trans
    ((itoProcessCLM_condExp hB T hBmeas φ hij).trans (hmod i).symm)

/-- Null completeness is used only to promote adaptedness of an actual
augmented-filtration representative. The martingale identity was proved
independently from filtered Brownian increments. -/
theorem martingale_of_augmented_modification (T : ℝ≥0)
    (hBmeas : ∀ u, Measurable (B u))
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hmod : ∀ t, X t =ᵐ[μ]
      (itoProcessCLM hB.toIsPreBrownianReal T t hBmeas φ : Ω → ℝ)) :
    Martingale X 𝓕 μ :=
  martingale_of_modification hB T hBmeas φ
    (fun t => (hX t).mono (FilteredBrownianBridge.augmented_le hB hBmeas hnull t)) hmod

/-- The existing actual natural-predictable integral has an everywhere
continuous martingale representative in an arbitrary Brownian filtration
containing the ambient measurable null sets at time zero. On a single common
event it agrees at every horizon time with the port's actual continuous
integral, so later evaluation at random times does not select exceptional
fixed-time versions. The process is frozen past its finite horizon. -/
theorem exists_continuous_martingale_modification (T : ℝ≥0)
    (hBmeas : ∀ u, Measurable (B u))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∃ X : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous fun t => X t ω) ∧
      Martingale X 𝓕 μ ∧
      (∀ t, X t =ᵐ[μ]
        (itoProcessCLM hB.toIsPreBrownianReal T t hBmeas φ : Ω → ℝ)) ∧
      (∀ t ω, X t ω = X (min t T) ω) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
        X t ω = itoContinuousMod T hBmeas φ t ω) := by
  obtain ⟨Y, hYmod, hYcont, _, hYadapt⟩ :=
    MathFin.ItoIntegralProcessLocalMartingaleGeneral.exists_continuous_localMartingale_modification
      hB.toIsPreBrownianReal T hBmeas hBcont φ
  let X : ℝ≥0 → Ω → ℝ := fun t => Y (min t T)
  have hXcont (ω : Ω) : Continuous fun t => X t ω :=
    (hYcont ω).comp (continuous_id.min continuous_const)
  have hXadapt : StronglyAdapted (augFiltration (μ := μ) hBmeas) X :=
    fun t => (hYadapt (min t T)).mono
      ((augFiltration (μ := μ) hBmeas).mono (min_le_left t T))
  have hXmod (t : ℝ≥0) : X t =ᵐ[μ]
      (itoProcessCLM hB.toIsPreBrownianReal T t hBmeas φ : Ω → ℝ) := by
    rw [HorizonExtension.itoProcess_eq_clamp hB.toIsPreBrownianReal T t hBmeas φ]
    exact hYmod (min t T) (min_le_right t T)
  refine ⟨X, hXcont, martingale_of_augmented_modification hB T hBmeas hnull φ
    hXadapt hXmod, hXmod, ?_, ?_⟩
  · intro t ω
    simp only [X, min_eq_left (min_le_right t T)]
  · have hleft : ∀ᵐ ω ∂μ, Continuous fun t : Icc (0 : ℝ≥0) T => X t ω :=
      ae_of_all μ fun ω => (hXcont ω).comp continuous_subtype_val
    have hright : ∀ᵐ ω ∂μ, Continuous fun t : Icc (0 : ℝ≥0) T =>
        itoContinuousMod T hBmeas φ t ω := by
      filter_upwards [itoContinuousMod_continuousOn hB.toIsPreBrownianReal T hBmeas
        hBcont φ] with ω hω
      exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
    have he (t : Icc (0 : ℝ≥0) T) : X t =ᵐ[μ] itoContinuousMod T hBmeas φ t :=
      (hXmod t).trans (itoContinuousMod_modification hB.toIsPreBrownianReal T hBmeas
        hBcont φ t.property.2).symm
    filter_upwards [indistinguishable_of_modification hleft hright he] with ω hω t ht
    exact hω ⟨t, bot_le, ht⟩

end ItoPort.FilteredItoMartingale
