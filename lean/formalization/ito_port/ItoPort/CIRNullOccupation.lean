import ItoPort.CIRSingletonOccupation
import ItoPort.OccupationAbsoluteContinuity

/-! # Actual CIR occupation is absolutely continuous in state

Smooth absolute-value Itô formulas give uniform interval occupation bounds
for each stopped clipped solution. Measure domination then removes arbitrary
Lebesgue-null state sets. Actual nonexplosion removes all localization stops.
No transition density, stationary law, or occupation identity is assumed.
-/

noncomputable section
namespace ItoPort.CIRNullOccupation
open MeasureTheory ProbabilityTheory Filter Set
open CIRExitTimes CIRPredictable CIRLocalCoefficients CIRLyapunovFormula
open CIRSingletonOccupation
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F a b x : ℝ}
  (S : AllTimeClippedSolution.GlobalSolution (μ := μ) hBmeas
    (clippedDrift a b) (clippedDiffusion F a b) x)

/-- Only active stopped time is included in this occupation law. -/
theorem stopped_map_absolutelyContinuous (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    (((timeMeasure_T T).prod μ).restrict {z | mask S z.1 z.2 = 1}).map
      (Function.uncurry (state S)) ≪ volume := by
  apply OccupationAbsoluteContinuity.map_restrict_absolutelyContinuous (μ := μ) x
    (B := 1 + |b|) (Q := 2 * b / F) (R := |b| + |x|) (v := 2 * a / F)
    (Y := state S T) (drift := Function.uncurry (driftCoefficient S))
    (variance := fun z => diffusionCoefficient S z.1 z.2 ^ 2)
    (by positivity) (by positivity) (by positivity)
    (state_measurable S) (drift_measurable S) ((diffusion_measurable S).pow_const 2)
    (((state_adapted S T).mono ((augFiltration (μ := μ) hBmeas).le T)).measurable)
    (ae_of_all _ (fun z => driftCoefficient_abs_le S ha hx z.1 z.2))
    (ae_of_all _ (fun z => (variance_bounds S hF ha hx z.1 z.2).1))
    (ae_of_all _ (terminal_distance_bound S ha hx T x))
    (measurableSet_eq_fun (mask_measurable S) measurable_const)
  · exact ae_of_all _ (fun z hz => by
      have he := (variance_bounds S hF ha hx z.1 z.2).2
      have hm : mask S z.1 z.2 = 1 := hz
      simpa only [hm, mul_one] using he)
  · intro c ε hε
    obtain ⟨M, hM, hMzero, hformula⟩ := barrier_formula S hB hBcont hF ha hx T c ε hε
    exact SingletonOccupation.expected_identity_of_pathwise c x
      (SingletonOccupation.generator_integrable c hε (state_measurable S)
        (drift_measurable S) ((diffusion_measurable S).pow_const 2)
        (ae_of_all _ (fun z => driftCoefficient_abs_le S ha hx z.1 z.2))
        (ae_of_all _ (fun z => (variance_bounds S hF ha hx z.1 z.2).1)))
      hM hMzero hformula

theorem stopped_ae_property (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b) (T : ℝ≥0)
    {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume, p y) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, 0 < mask S z.1 z.2 → p (state S z.1 z.2) := by
  have he := OccupationAbsoluteContinuity.ae_property_of_map_restrict (state_measurable S)
    (measurableSet_eq_fun (mask_measurable S) measurable_const)
    (stopped_map_absolutelyContinuous S hB hBcont hF ha hx T) hp
  filter_upwards [he] with z hz hm
  apply hz
  change mask S z.1 z.2 = 1
  unfold mask stoppingMask at hm ⊢
  split_ifs at hm ⊢ <;> norm_num at *

/-- The diffusion-weighted transfer needed by generalized Itô approximation. -/
theorem stopped_ae_property_of_diffusion_ne_zero (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b) (T : ℝ≥0)
    {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume, p y) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      diffusionCoefficient S z.1 z.2 ≠ 0 → p (state S z.1 z.2) := by
  filter_upwards [stopped_ae_property S hB hBcont hF ha hx T hp] with z hz hσ
  apply hz
  unfold diffusionCoefficient stoppingMask at hσ
  unfold mask stoppingMask
  split_ifs at * <;> norm_num at *

variable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "Sn" => CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx
local notation "τn" => CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx

/-- Arbitrary Lebesgue-a.e. facts hold in the actual time-probability product. -/
theorem ae_property (T : ℝ≥0) {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume, p y) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, p (X z.1 z.2) := by
  have hb := CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx
  have hstopped : ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ n : ℕ,
      0 < mask (Sn n) z.1 z.2 → p (state (Sn n) z.1 z.2) :=
    ae_all_iff.mpr fun n => stopped_ae_property (Sn n) hB hBcont
      (lt_trans zero_lt_one hF) (CIRLocalization.lower_pos x n)
      ⟨(CIRLocalization.initial_mem_interval hx n).1.le,
        (CIRLocalization.initial_mem_interval hx n).2.le⟩ T hp
  have htime : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hstopped, htime, Measure.quasiMeasurePreserving_snd.ae
      (CIRUnclippedPath.exits_unbounded_ae hB hBmeas hBcont F x hF hx hb),
    Measure.quasiMeasurePreserving_snd.ae
      (CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hb)]
    with z hst htime hexit hagree
  obtain ⟨n, hn⟩ := hexit T
  have hpre : (z.1 : WithTop ℝ≥0) ≤ τn n z.2 :=
    ((WithTop.coe_le_coe.mpr htime.2).trans_lt hn).le
  have hmask : 0 < mask (Sn n) z.1 z.2 := by
    change 0 < if (z.1 : WithTop ℝ≥0) ≤ τn n z.2 then (1 : ℝ) else 0
    rw [ite_eq_left hpre]
    exact zero_lt_one
  have he := hst n hmask
  change p (stoppedState (CIRLocalization.lower x n) (CIRLocalization.upper x n)
    (Sn n).process z.1 z.2) at he
  rw [CIRStoppedCoefficients.stoppedState_eq_before hpre, ← hagree n z.1 hpre] at he
  exact he

/-- Every fixed Lebesgue-null set occupies zero actual path time. -/
theorem ae_path_occupation_null (T : ℝ≥0) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ ω ∂μ, timeMeasure_T T {t | X t ω ∈ N} = 0 := by
  have hp : ∀ᵐ y ∂volume, y ∉ N := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hN
  have he := ae_property hB hBmeas hBcont F x hF hx T hp
  have hs : ∀ᵐ z ∂μ.prod (timeMeasure_T T), X z.2 z.1 ∉ N := by
    apply ae_of_ae_map (μ := μ.prod (timeMeasure_T T))
      (p := fun z : ℝ≥0 × Ω => X z.1 z.2 ∉ N) measurable_swap.aemeasurable
    simpa only [Measure.prod_swap] using he
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with ω hω
  simpa only [ae_iff, not_not] using hω

/-- One conull event works for all finite horizons for each fixed null set. -/
theorem ae_path_occupation_null_all_horizons {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, timeMeasure_T T {t | X t ω ∈ N} = 0 := by
  have hi : ∀ᵐ ω ∂μ, ∀ m : ℕ, timeMeasure_T (m : ℝ≥0) {t | X t ω ∈ N} = 0 :=
    ae_all_iff.mpr fun m => ae_path_occupation_null hB hBmeas hBcont F x hF hx m hN
  filter_upwards [hi] with ω hω T
  have hmeasure : timeMeasure_T T ≤ timeMeasure_T (AllTimePathGluing.horizonIndex T) :=
    Measure.restrict_mono
      (Ioc_subset_Ioc_right (AllTimePathGluing.lt_horizonIndex T).le) le_rfl
  exact le_antisymm ((hmeasure _).trans_eq (hω _)) bot_le

end ItoPort.CIRNullOccupation
