import ItoPort.FilteredBrownianBridge
import ItoPort.PolicyTimeChange

/-!
# Brownian motion under a positive deterministic linear clock

The scaled driver is the actual path W(t)=B(κt)/√κ. Brownian laws come from
mathlib's proved scaling theorem; filtered increment independence and exact
natural-filtration transport are established here. Predictable time-coordinate
transport is proved directly on the generating sets.
-/

noncomputable section
namespace ItoPort.BrownianClock
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

def driver (B : ℝ≥0 → Ω → ℝ) (κ : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (Real.sqrt κ)⁻¹ * B (κ * t) ω

def filtration (κ : ℝ≥0) (hk : 0 < κ) (𝓕 : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 mΩ :=
  PolicyTimeChange.filtration (OrderIso.mulLeft₀ κ hk) 𝓕

theorem measurable (hBm : ∀ t, Measurable (B t)) (κ : ℝ≥0) (t : ℝ≥0) :
    Measurable (driver B κ t) := measurable_const.mul (hBm (κ * t))

theorem continuous (hBc : ∀ ω, Continuous (fun t => B t ω)) (κ : ℝ≥0) (ω : Ω) :
    Continuous (fun t => driver B κ t ω) :=
  continuous_const.mul ((hBc ω).comp (continuous_const.mul continuous_id))

theorem isPreBrownian (hB : IsPreBrownianReal B μ) {κ : ℝ≥0} (hk : 0 < κ) :
    IsPreBrownianReal (driver B κ) μ := hB.smul hk.ne'

theorem isFilteredPreBrownian {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ) {κ : ℝ≥0} (hk : 0 < κ) :
    IsFilteredPreBrownian (driver B κ) (filtration κ hk 𝓕) μ where
  toIsPreBrownianReal := isPreBrownian hB.toIsPreBrownianReal hk
  stronglyAdapted t := stronglyMeasurable_const.mul (hB.stronglyAdapted (κ * t))
  indep s t hst := by
    have hi : @IndepFun Ω ℝ Ω mΩ inferInstance (𝓕 (κ * s))
        (B (κ * t) - B (κ * s)) id μ := by
      simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using
        hB.indep (κ * s) (κ * t) (mul_le_mul_right hst κ)
    have hc := hi.comp
      (measurable_const.mul measurable_id : Measurable (fun y : ℝ => (Real.sqrt κ)⁻¹ * y))
      (measurable_id : @Measurable Ω Ω (𝓕 (κ * s)) (𝓕 (κ * s)) id)
    change @IndepFun Ω ℝ Ω mΩ inferInstance (𝓕 (κ * s))
      (fun ω => (Real.sqrt κ)⁻¹ * (B (κ * t) ω - B (κ * s) ω)) id μ at hc
    have he : (fun ω => (Real.sqrt κ)⁻¹ * (B (κ * t) ω - B (κ * s) ω)) =
        driver B κ t - driver B κ s := by
      funext ω
      simp only [driver, Pi.sub_apply, mul_sub]
    rw [he] at hc
    change Indep (MeasurableSpace.comap (driver B κ t - driver B κ s) inferInstance)
      (𝓕 (κ * s)) μ
    simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hc

/-- Nonzero amplitude and the clock bijection recover every old past sample. -/
theorem natural_at (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ) (t : ℝ≥0) :
    natFiltration (measurable hBm κ) t = natFiltration hBm (κ * t) := by
  apply le_antisymm
  · change (⨆ s ≤ t, MeasurableSpace.comap (driver B κ s) inferInstance) ≤ _
    refine iSup₂_le fun s hs => ?_
    have hm : Measurable[natFiltration hBm (κ * t)] (B (κ * s)) :=
      ((Filtration.stronglyAdapted_natural (fun u => (hBm u).stronglyMeasurable) (κ * s)).measurable).mono
        ((natFiltration hBm).mono (mul_le_mul_right hs κ)) le_rfl
    exact (measurable_const.mul hm).comap_le
  · change (⨆ s ≤ κ * t, MeasurableSpace.comap (B s) inferInstance) ≤ _
    refine iSup₂_le fun s hs => ?_
    have hst : s / κ ≤ t := (div_le_iff₀ hk).mpr (by simpa only [mul_comm] using hs)
    have hm : Measurable[natFiltration (measurable hBm κ) t] (driver B κ (s / κ)) :=
      ((Filtration.stronglyAdapted_natural (fun u => (measurable hBm κ u).stronglyMeasurable)
        (s / κ)).measurable).mono ((natFiltration (measurable hBm κ)).mono hst) le_rfl
    have he : B s = fun ω => Real.sqrt κ * driver B κ (s / κ) ω := by
      funext ω
      have htime : κ * (s / κ) = s := by field_simp
      have hsq : Real.sqrt (κ : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hk)
      simp only [driver, htime, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
    rw [he]
    exact (measurable_const.mul hm).comap_le

theorem natural_eq (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ) :
    natFiltration (measurable hBm κ) = filtration κ hk (natFiltration hBm) := by
  apply Filtration.ext
  funext t
  exact natural_at hBm hk t

theorem augmented_at (hBm : ∀ t, Measurable (B t)) {κ : ℝ≥0} (hk : 0 < κ) (t : ℝ≥0) :
    augFiltration (μ := μ) (measurable hBm κ) t = augFiltration (μ := μ) hBm (κ * t) := by
  simp only [augFiltration_apply, natural_at hBm hk t]

/-- An increasing time bijection transports the predictable generating sets. -/
theorem predictable_clock_measurable (e : ℝ≥0 ≃o ℝ≥0) (𝓕 : Filtration ℝ≥0 mΩ) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω)
      (PolicyTimeChange.filtration e 𝓕).predictable 𝓕.predictable
      (fun z => (e z.1, z.2)) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    have hz : e (0 : ℝ≥0) = 0 := e.map_bot
    rw [MeasurableSpace.map_def]
    change MeasurableSet[(PolicyTimeChange.filtration e 𝓕).predictable]
      ((fun z : ℝ≥0 × Ω => (e z.1, z.2)) ⁻¹' ({0} ×ˢ A))
    have he : (fun z : ℝ≥0 × Ω => (e z.1, z.2)) ⁻¹' ({0} ×ˢ A) = {0} ×ˢ A := by
      ext z
      simp only [mem_preimage, mem_prod, mem_singleton_iff]
      rw [show e z.1 = 0 ↔ z.1 = 0 from
        ⟨fun h => e.injective (h.trans hz.symm), fun h => h ▸ hz⟩]
    rw [he]
    apply measurableSet_predictable_singleton_bot_prod
    change MeasurableSet[𝓕 (e 0)] A
    change MeasurableSet[𝓕 0] A at hA
    exact hz.symm ▸ hA
  · intro i A hA
    rw [MeasurableSpace.map_def]
    have he : (fun z : ℝ≥0 × Ω => (e z.1, z.2)) ⁻¹' (Ioi i ×ˢ A) = Ioi (e.symm i) ×ˢ A := by
      ext z
      simp only [mem_preimage, mem_prod, mem_Ioi, e.symm_apply_lt]
    rw [he]
    apply measurableSet_predictable_Ioi_prod
    change MeasurableSet[𝓕 (e (e.symm i))] A
    exact (e.apply_symm_apply i).symm ▸ hA

theorem natural_predictable_clock_measurable (hBm : ∀ t, Measurable (B t))
    {κ : ℝ≥0} (hk : 0 < κ) :
    @Measurable (ℝ≥0 × Ω) (ℝ≥0 × Ω)
      (natFiltration (measurable hBm κ)).predictable (natFiltration hBm).predictable
      (fun z => (κ * z.1, z.2)) := by
  rw [natural_eq hBm hk]
  exact predictable_clock_measurable (OrderIso.mulLeft₀ κ hk) (natFiltration hBm)

end ItoPort.BrownianClock
