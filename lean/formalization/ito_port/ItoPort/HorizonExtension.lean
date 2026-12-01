/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho

Modified and extended for the CIR formalization, 2026-10-01.
The predictable indicator construction adapts the measure-theoretic helper
`exists_fullHorizon_extension` in MathFin/Foundations/ItoFormulaProcess.lean
(lines 64–101 at upstream commit 3559d7afc6f708f03dca11a4f36fd8894f06f166).
Only that standalone helper is used as a source: no Itô-formula proof or its
imports are used. Here the extension is finite-to-finite, a linear isometry,
and retains its actual representative, support, and Itô consistency laws.
-/
import MathFin.Foundations.ItoProcessPredictable

/-!
# Zero extension between actual finite-horizon Itô integrand spaces

Both horizons use the same absolute-time Brownian natural filtration. The
extension is the actual predictable indicator of `(0,a] × Ω`; it preserves
the L² norm and is zero after `a`. Density of `a`-bounded simple processes
then proves equality of the actual terminal Itô integrals. Conditional
expectation gives consistency of the actual L² processes at every time.

The continuous modifications agree, on one common full-measure event, with
the smaller-horizon process clamped at `a`. No SDE or infinite-horizon
integrability is assumed.
-/

noncomputable section

namespace ItoPort.HorizonExtension

open MeasureTheory ProbabilityTheory Filter
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcess MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure μ]

/-- The small-horizon predictable time band. -/
def band (a : ℝ≥0) : Set (ℝ≥0 × Ω) := Set.Ioc 0 a ×ˢ Set.univ

lemma band_measurable (a : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) :
    MeasurableSet[(natFiltration hBmeas).predictable] (band (Ω := Ω) a) :=
  measurableSet_predictable_Ioc_prod (𝓕 := natFiltration hBmeas) 0 a MeasurableSet.univ

/-- Restricting the larger predictable trim to the small band recovers the small trim. -/
theorem trim_restrict_band (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) :
    (trimMeasure_T (μ := μ) T hBmeas).restrict (band a) =
      trimMeasure_T (μ := μ) a hBmeas := by
  unfold band
  rw [trimMeasure_T_eq_restrict T hBmeas,
    Measure.restrict_restrict_of_subset
      (Set.prod_mono (Set.Ioc_subset_Ioc le_rfl haT) Set.Subset.rfl),
    trimMeasure_T_eq_restrict a hBmeas]

/-- The small-horizon predictable measure is dominated by the large-horizon one. -/
theorem trim_le (a T : ℝ≥0) (haT : a ≤ T) (hBmeas : ∀ t, Measurable (B t)) :
    trimMeasure_T (μ := μ) a hBmeas ≤ trimMeasure_T (μ := μ) T hBmeas := by
  rw [← trim_restrict_band a T haT hBmeas]
  exact Measure.restrict_le_self

private lemma indicator_congr_small (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) {f g : ℝ≥0 × Ω → ℝ}
    (hfg : f =ᵐ[trimMeasure_T (μ := μ) a hBmeas] g) :
    (band a).indicator f =ᵐ[trimMeasure_T (μ := μ) T hBmeas] (band a).indicator g := by
  let : MeasurableSpace (ℝ≥0 × Ω) := (natFiltration hBmeas).predictable
  have hr : f =ᵐ[(trimMeasure_T (μ := μ) T hBmeas).restrict (band a)] g := by
    rwa [trim_restrict_band a T haT hBmeas]
  exact (ae_eq_restrict_iff_indicator_ae_eq (band_measurable a hBmeas)).mp hr

private lemma extension_memLp (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    MemLp ((band a).indicator ⇑φ) 2 (trimMeasure_T (μ := μ) T hBmeas) := by
  change eLpNorm ((band a).indicator ⇑φ) 2 (trimMeasure_T (μ := μ) T hBmeas) < ∞
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (band_measurable a hBmeas),
    trim_restrict_band a T haT hBmeas]
  exact Lp.memLp φ

private def extension (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  (extension_memLp a T haT hBmeas φ).toLp ((band a).indicator ⇑φ)

private lemma extension_coeFn (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    ⇑(extension a T haT hBmeas φ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      (band a).indicator ⇑φ :=
  (extension_memLp a T haT hBmeas φ).coeFn_toLp

/-- The actual zero extension, as a real linear isometry between finite-horizon spaces. -/
def zeroExtend (a T : ℝ≥0) (haT : a ≤ T) (hBmeas : ∀ t, Measurable (B t)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas) →ₗᵢ[ℝ]
      Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) where
  toFun := extension a T haT hBmeas
  map_add' φ ψ := by
    apply Lp.ext
    have hind := indicator_congr_small a T haT hBmeas (Lp.coeFn_add φ ψ)
    filter_upwards [extension_coeFn a T haT hBmeas (φ + ψ),
      extension_coeFn a T haT hBmeas φ, extension_coeFn a T haT hBmeas ψ,
      Lp.coeFn_add (extension a T haT hBmeas φ) (extension a T haT hBmeas ψ), hind]
      with z hs hφ hψ ha hi
    rw [hs, hi, ha, Pi.add_apply, hφ, hψ]
    by_cases hz : z ∈ band a <;> simp [hz]
  map_smul' c φ := by
    apply Lp.ext
    have hind := indicator_congr_small a T haT hBmeas (Lp.coeFn_smul c φ)
    filter_upwards [extension_coeFn a T haT hBmeas (c • φ),
      extension_coeFn a T haT hBmeas φ, Lp.coeFn_smul c (extension a T haT hBmeas φ), hind]
      with z hs hφ hc hi
    rw [hs, hi, RingHom.id_apply, hc, Pi.smul_apply, hφ]
    by_cases hz : z ∈ band a <;> simp [hz]
  norm_map' φ := by
    change ‖(extension_memLp a T haT hBmeas φ).toLp _‖ = ‖φ‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict (band_measurable a hBmeas),
      trim_restrict_band a T haT hBmeas, Lp.norm_def]

/-- The large-horizon representative is precisely the predictable zero extension. -/
theorem zeroExtend_coeFn (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    ⇑(zeroExtend a T haT hBmeas φ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      (band a).indicator ⇑φ :=
  extension_coeFn a T haT hBmeas φ

/-- The extension agrees with the original integrand on its original horizon. -/
theorem zeroExtend_agrees (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    ⇑(zeroExtend a T haT hBmeas φ) =ᵐ[trimMeasure_T (μ := μ) a hBmeas] ⇑φ := by
  refine ((zeroExtend_coeFn a T haT hBmeas φ).filter_mono
    (ae_mono (trim_le a T haT hBmeas))).trans ?_
  filter_upwards [ae_fst_mem_Ioc_trimMeasure_T (μ := μ) a hBmeas] with z hz
  exact Set.indicator_of_mem (show z ∈ band a from ⟨hz, Set.mem_univ _⟩) _

/-- Unlike an arbitrary extension, this actual extension vanishes beyond the old horizon. -/
theorem zeroExtend_vanishes_after (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    ∀ᵐ z ∂(trimMeasure_T (μ := μ) T hBmeas), a < z.1 →
      (zeroExtend a T haT hBmeas φ) z = 0 := by
  filter_upwards [zeroExtend_coeFn a T haT hBmeas φ] with z hz haz
  rw [hz, Set.indicator_of_notMem (fun h => not_le_of_gt haz h.1.2)]

/-- Zero extension preserves the actual predictable L² norm exactly. -/
theorem zeroExtend_norm (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    ‖zeroExtend a T haT hBmeas φ‖ = ‖φ‖ :=
  (zeroExtend a T haT hBmeas).norm_map φ

/-- On bounded simple processes, zero extension is the same simple process in the larger space. -/
theorem zeroExtend_simpleAssembly (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (V : TBoundedSP a hBmeas) :
    zeroExtend a T haT hBmeas (simpleAssembly_T (μ := μ) a hBmeas V) =
      simpleAssembly_T (μ := μ) T hBmeas ⟨V.val, fun p hp => (V.property p hp).trans haT⟩ := by
  apply Lp.ext
  have hsmall : ⇑(simpleAssembly_T (μ := μ) a hBmeas V)
      =ᵐ[trimMeasure_T (μ := μ) a hBmeas] Function.uncurry ⇑V.val :=
    (memLp_uncurry_trim_T a hBmeas V.val).coeFn_toLp
  have hind := indicator_congr_small a T haT hBmeas hsmall
  have hlarge : ⇑(simpleAssembly_T (μ := μ) T hBmeas
      ⟨V.val, fun p hp => (V.property p hp).trans haT⟩)
      =ᵐ[trimMeasure_T (μ := μ) T hBmeas] Function.uncurry ⇑V.val :=
    (memLp_uncurry_trim_T T hBmeas V.val).coeFn_toLp
  filter_upwards [zeroExtend_coeFn a T haT hBmeas (simpleAssembly_T a hBmeas V),
    hind, hlarge, ae_fst_mem_Ioc_trimMeasure_T (μ := μ) T hBmeas]
    with z he hi hl ht
  rw [he, hi, hl]
  by_cases hza : z.1 ≤ a
  · exact Set.indicator_of_mem (show z ∈ band a from ⟨⟨ht.1, hza⟩, Set.mem_univ _⟩) _
  · rw [Set.indicator_of_notMem (fun h => hza h.1.2)]
    exact (uncurry_eq_zero_of_lt V (lt_of_not_ge hza) z.2).symm

variable (hB : IsPreBrownianReal B μ)

/-- Actual terminal Itô integrals are invariant under finite-horizon zero extension. -/
theorem itoIntegral_zeroExtend (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    itoIntegralCLM_T hB T hBmeas (zeroExtend a T haT hBmeas φ) =
      itoIntegralCLM_T hB a hBmeas φ := by
  refine congrFun (DenseRange.equalizer (simpleAssembly_T_denseRange (μ := μ) a hBmeas)
    ((itoIntegralCLM_T hB T hBmeas).comp
      (zeroExtend a T haT hBmeas).toContinuousLinearMap).continuous
    (itoIntegralCLM_T hB a hBmeas).continuous (funext fun V => ?_)) φ
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [zeroExtend_simpleAssembly, itoIntegralCLM_T_simpleAssembly_T,
    itoIntegralCLM_T_simpleAssembly_T]

/-- The actual L² processes agree at every absolute time, not just before the old horizon. -/
theorem itoProcess_zeroExtend (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (t : ℝ≥0)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    itoProcessCLM hB T t hBmeas (zeroExtend a T haT hBmeas φ) =
      itoProcessCLM hB a t hBmeas φ := by
  rw [itoProcessCLM_eq_condExpL2, itoIntegral_zeroExtend,
    ← itoProcessCLM_eq_condExpL2]

/-- Beyond its horizon, the finite-horizon L² process is its terminal integral. -/
theorem itoProcess_eq_terminal_of_le (a t : ℝ≥0) (hat : a ≤ t)
    (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    itoProcessCLM hB a t hBmeas φ = itoIntegralCLM_T hB a hBmeas φ := by
  refine congrFun (DenseRange.equalizer (simpleAssembly_T_denseRange (μ := μ) a hBmeas)
    (itoProcessCLM hB a t hBmeas).continuous (itoIntegralCLM_T hB a hBmeas).continuous
    (funext fun V => ?_)) φ
  simp only [Function.comp_apply, itoProcessCLM_simpleAssembly_T,
    itoIntegralCLM_T_simpleAssembly_T, itoSimpleProcessLp, itoSimpleLp]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall fun ω => congrFun
    (itoSimpleProcess_eq_itoSimple hBmeas V.val (fun p hp => (V.property p hp).trans hat)) ω

/-- Clamping absolute time at the horizon leaves the actual L² process unchanged. -/
theorem itoProcess_eq_clamp (a t : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    itoProcessCLM hB a t hBmeas φ = itoProcessCLM hB a (min t a) hBmeas φ := by
  rcases le_total t a with hta | hat
  · rw [min_eq_left hta]
  · rw [min_eq_right hat, itoProcessCLM_terminal_eq,
      itoProcess_eq_terminal_of_le hB a t hat hBmeas φ]

include hB in
/-- On one common full-measure event, the large-horizon continuous modification is
 the old continuous modification clamped at the old horizon. -/
theorem itoContinuousMod_zeroExtend (a T : ℝ≥0) (haT : a ≤ T)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) a hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      itoContinuousMod T hBmeas (zeroExtend a T haT hBmeas φ) t ω =
        itoContinuousMod a hBmeas φ (min t a) ω := by
  have hleft : ∀ᵐ ω ∂μ, Continuous fun t : Set.Icc (0 : ℝ≥0) T =>
      itoContinuousMod T hBmeas (zeroExtend a T haT hBmeas φ) t ω := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont
      (zeroExtend a T haT hBmeas φ)] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
  have hright : ∀ᵐ ω ∂μ, Continuous fun t : Set.Icc (0 : ℝ≥0) T =>
      itoContinuousMod a hBmeas φ (min t.val a) ω := by
    filter_upwards [itoContinuousMod_continuousOn hB a hBmeas hBcont φ] with ω hω
    exact hω.comp_continuous (continuous_subtype_val.min continuous_const)
      (fun _ => ⟨zero_le, min_le_right _ _⟩)
  have he : ∀ t : Set.Icc (0 : ℝ≥0) T,
      (fun ω => itoContinuousMod T hBmeas (zeroExtend a T haT hBmeas φ) t ω) =ᵐ[μ]
        (fun ω => itoContinuousMod a hBmeas φ (min t.val a) ω) := by
    intro t
    filter_upwards [itoContinuousMod_modification hB T hBmeas hBcont
      (zeroExtend a T haT hBmeas φ) t.property.2,
      itoContinuousMod_modification hB a hBmeas hBcont φ (min_le_right t.val a)]
      with ω hl hr
    rw [hl, hr, itoProcess_zeroExtend, itoProcess_eq_clamp hB a t.val hBmeas φ]
  filter_upwards [indistinguishable_of_modification hleft hright he] with ω hω t ht
  exact hω ⟨t, zero_le, ht⟩

end ItoPort.HorizonExtension
