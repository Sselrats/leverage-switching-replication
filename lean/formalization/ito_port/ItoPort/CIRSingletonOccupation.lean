import ItoPort.CIRLyapunovFormula
import ItoPort.SingletonOccupation

/-!
# Zero singleton occupation for the actual constructed CIR process

Smooth absolute-value barriers are inserted into the proved compact Itô formula
for each actual stopped clipped solution. The actual raw Itô integral supplies
integrability and centering. Nondegeneracy is used only while the stopping mask
is active, so time spent at the stopped boundary after exit is never counted.
The actual common-event localization then removes the stops. No transition
density, barrier formula, occupation estimate, or Lyapunov bound is assumed.
-/

noncomputable section
namespace ItoPort.CIRSingletonOccupation

open MeasureTheory ProbabilityTheory Filter Set
open CIRExitTimes CIRPredictable CIRLocalCoefficients CIRLyapunovFormula
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F a b x : ℝ}
  (S : AllTimeClippedSolution.GlobalSolution (μ := μ) hBmeas
    (clippedDrift a b) (clippedDiffusion F a b) x)

/-- The mask remains present even when the contact point is an exit boundary. -/
def mask : ℝ≥0 → Ω → ℝ := stoppingMask (exitTime a b S.process)

theorem state_measurable : Measurable (Function.uncurry (state S)) :=
  (stronglyMeasurable_uncurry
    (state_stronglyPredictable (state_adapted S) (state_continuous S))).measurable

theorem mask_measurable : Measurable (Function.uncurry (mask S)) :=
  (stronglyMeasurable_uncurry (stoppingMask_stronglyPredictable
    (exitTime_isStoppingTime a b S.adapted S.continuous))).measurable

theorem drift_measurable : Measurable (Function.uncurry (driftCoefficient S)) :=
  (stronglyMeasurable_uncurry ((driftCoefficient_adapted S).isStronglyPredictable_of_leftContinuous
    (driftCoefficient_leftContinuous S))).measurable

theorem diffusion_measurable : Measurable (Function.uncurry (diffusionCoefficient S)) :=
  (stronglyMeasurable_uncurry
    ((diffusionCoefficient_adapted S).isStronglyPredictable_of_leftContinuous
      (diffusionCoefficient_leftContinuous S))).measurable

theorem mask_mem (t : ℝ≥0) (ω : Ω) : mask S t ω ∈ Icc (0 : ℝ) 1 := by
  unfold mask stoppingMask
  split_ifs <;> norm_num

theorem variance_bounds (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b)
    (t : ℝ≥0) (ω : Ω) :
    diffusionCoefficient S t ω ^ 2 ∈ Icc (0 : ℝ) (2 * b / F) ∧
      (2 * a / F) * mask S t ω ≤ diffusionCoefficient S t ω ^ 2 :=
  SingletonOccupation.cir_masked_variance_bounds hF ha (state_mem S hx t ω)
    (SingletonOccupation.stoppingMask_zero_or_one (exitTime a b S.process) t ω)

theorem terminal_distance_bound (ha : 0 < a) (hx : x ∈ Icc a b)
    (T : ℝ≥0) (c : ℝ) (ω : Ω) : |state S T ω - c| ≤ |b| + |c| := by
  have hs : |state S T ω| ≤ |b| := by
    rw [abs_of_pos (state_positive S ha hx T ω)]
    exact (state_mem S hx T ω).2.trans (le_abs_self b)
  exact (abs_sub _ _).trans (add_le_add hs le_rfl)

/-- Every positive smoothing parameter has a proved pathwise barrier formula
with an actual integrable centered terminal Itô integral. -/
theorem barrier_formula (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b)
    (T : ℝ≥0) (c ε : ℝ) (hε : 0 < ε) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ (∫ ω, M ω ∂μ) = 0 ∧
      ∀ᵐ ω ∂μ, SmoothAbsBarrier.value c ε (state S T ω) =
        SmoothAbsBarrier.value c ε x +
          (∫ t, SingletonOccupation.generator c ε (Function.uncurry (state S))
            (Function.uncurry (driftCoefficient S))
            (fun z => diffusionCoefficient S z.1 z.2 ^ 2) (t, ω) ∂timeMeasure_T T) + M ω := by
  obtain ⟨ψ, _, he⟩ := CompactItoFormula.terminal_formula hB T hBmeas hBcont
    isOpen_univ (SmoothAbsBarrier.value_contDiff c hε).contDiffOn
    (a := a) (b := b) (subset_univ _)
    (state S) (driftCoefficient S) (diffusionCoefficient S) x
    (state_adapted S) (state_continuous S) (state_mem S hx)
    (driftCoefficient_adapted S) (driftCoefficient_leftContinuous S)
    (diffusionCoefficient_adapted S) (diffusionCoefficient_leftContinuous S)
    (show 0 ≤ 1 + |b| by positivity) (Real.sqrt_nonneg (2 * b / F))
    (fun t _ ω => driftCoefficient_abs_le S ha hx t ω)
    (fun t _ ω => diffusionCoefficient_abs_le S hF hx t ω)
    (state_equation S hB hBcont hF hx T)
  refine ⟨itoIntegralCLM_T hB T hBmeas ψ,
    (Lp.memLp _).integrable (by norm_num), integral_itoIntegralCLM_T hB T hBmeas ψ, ?_⟩
  have hm := itoContinuousMod_modification hB T hBmeas hBcont ψ (t := T) le_rfl
  rw [itoProcessCLM_terminal_eq hB T hBmeas] at hm
  have hsecond : iteratedDeriv 2 (SmoothAbsBarrier.value c ε) =
      SmoothAbsBarrier.curvature c ε := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact funext fun y => SmoothAbsBarrier.deriv_deriv_value c y hε
  filter_upwards [he, hm] with ω he hm
  rw [state_zero S ω, hm] at he
  convert he using 2
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    dsimp only
    rw [hsecond, SmoothAbsBarrier.deriv_value c _ hε]
    simp only [SingletonOccupation.generator, Function.uncurry_def]
    ring)

/-- The masked stopped path avoids a fixed state for product-almost every
(time, outcome). This conclusion excludes all post-exit holding time. -/
theorem stopped_ae_avoid_singleton (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b)
    (T : ℝ≥0) (c : ℝ) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, 0 < mask S z.1 z.2 → state S z.1 z.2 ≠ c := by
  apply SingletonOccupation.ae_avoid_singleton_of_barrier_identities (μ := μ)
    (ν := (timeMeasure_T T).prod μ) c x
    (v := 2 * a / F) (B := 1 + |b|) (Q := 2 * b / F) (R := |b| + |c|)
    (Y := state S T) (drift := Function.uncurry (driftCoefficient S))
    (variance := fun z => diffusionCoefficient S z.1 z.2 ^ 2)
    (by positivity) (state_measurable S) (mask_measurable S) (drift_measurable S)
    ((diffusion_measurable S).pow_const 2)
    (((state_adapted S T).mono ((augFiltration (μ := μ) hBmeas).le T)).measurable)
    (ae_of_all _ (fun z => mask_mem S z.1 z.2))
    (ae_of_all _ (fun z => driftCoefficient_abs_le S ha hx z.1 z.2))
    (ae_of_all _ (fun z => (variance_bounds S hF ha hx z.1 z.2).1))
    (ae_of_all _ (terminal_distance_bound S ha hx T c))
    (ae_of_all _ (fun z => (variance_bounds S hF ha hx z.1 z.2).2))
  intro ε hε
  obtain ⟨M, hM, hMzero, hformula⟩ := barrier_formula S hB hBcont hF ha hx T c ε hε
  exact SingletonOccupation.expected_identity_of_pathwise c x
    (SingletonOccupation.generator_integrable c hε (state_measurable S)
      (drift_measurable S) ((diffusion_measurable S).pow_const 2)
      (ae_of_all _ (fun z => driftCoefficient_abs_le S ha hx z.1 z.2))
      (ae_of_all _ (fun z => (variance_bounds S hF ha hx z.1 z.2).1)))
    hM hMzero hformula

/-- Fubini gives the actual masked time occupation of a stopped clipped path. -/
theorem stopped_path_occupation_null (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b)
    (T : ℝ≥0) (c : ℝ) :
    ∀ᵐ ω ∂μ, timeMeasure_T T {t | 0 < mask S t ω ∧ state S t ω = c} = 0 :=
  SingletonOccupation.ae_path_occupation_null
    (stopped_ae_avoid_singleton S hB hBcont hF ha hx T c)

variable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "Sn" => CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx
local notation "τn" => CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx

/-- The actual positive unclipped path avoids each fixed state for product-
almost every time and outcome. The proved Lyapunov bound removes localization. -/
theorem ae_avoid_singleton (T : ℝ≥0) (c : ℝ) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, X z.1 z.2 ≠ c := by
  have hb := CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx
  have hstopped : ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ n : ℕ,
      0 < mask (Sn n) z.1 z.2 → state (Sn n) z.1 z.2 ≠ c :=
    ae_all_iff.mpr fun n => stopped_ae_avoid_singleton (Sn n) hB hBcont
      (lt_trans zero_lt_one hF) (CIRLocalization.lower_pos x n)
      ⟨(CIRLocalization.initial_mem_interval hx n).1.le,
        (CIRLocalization.initial_mem_interval hx n).2.le⟩ T c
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
  intro he
  apply hst n hmask
  change stoppedState (CIRLocalization.lower x n) (CIRLocalization.upper x n)
    (Sn n).process z.1 z.2 = c
  rw [CIRStoppedCoefficients.stoppedState_eq_before hpre, ← hagree n z.1 hpre]
  exact he

/-- One product-a.e. event avoids every member of any fixed countable contact set. -/
theorem ae_avoid_countable (T : ℝ≥0) {K : Set ℝ} (hK : K.Countable) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, X z.1 z.2 ∉ K := by
  have he := SingletonOccupation.ae_avoid_countable
    («X» := Function.uncurry X) (mask := fun _ => (1 : ℝ)) hK
    (fun c _ => (ae_avoid_singleton hB hBmeas hBcont F x hF hx T c).mono
      (fun _ hc _ => hc))
  exact he.mono (fun _ h => h zero_lt_one)

/-- Countable knots occupy zero actual time on almost every constructed path. -/
theorem ae_path_countable_occupation_null (T : ℝ≥0) {K : Set ℝ} (hK : K.Countable) :
    ∀ᵐ ω ∂μ, timeMeasure_T T {t | X t ω ∈ K} = 0 := by
  have he := SingletonOccupation.ae_path_countable_occupation_null
    (τ := timeMeasure_T T) (μ := μ)
    («X» := Function.uncurry X) (mask := fun _ => (1 : ℝ)) hK
    (fun c _ => (ae_avoid_singleton hB hBmeas hBcont F x hF hx T c).mono
      (fun _ hc _ => hc))
  simpa only [Function.uncurry_def, zero_lt_one, true_and] using he

/-- The null occupation event can be chosen simultaneously for all finite horizons. -/
theorem ae_path_countable_occupation_null_all_horizons {K : Set ℝ} (hK : K.Countable) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, timeMeasure_T T {t | X t ω ∈ K} = 0 := by
  have hi : ∀ᵐ ω ∂μ, ∀ m : ℕ, timeMeasure_T (m : ℝ≥0) {t | X t ω ∈ K} = 0 :=
    ae_all_iff.mpr fun m =>
      ae_path_countable_occupation_null hB hBmeas hBcont F x hF hx m hK
  filter_upwards [hi] with ω hω T
  have hmeasure : timeMeasure_T T ≤ timeMeasure_T (AllTimePathGluing.horizonIndex T) :=
    Measure.restrict_mono
      (Ioc_subset_Ioc_right (AllTimePathGluing.lt_horizonIndex T).le) le_rfl
  exact le_antisymm ((hmeasure _).trans_eq (hω _)) bot_le

theorem ae_path_singleton_occupation_null_all_horizons (c : ℝ) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, timeMeasure_T T {t | X t ω = c} = 0 := by
  simpa only [mem_singleton_iff] using
    ae_path_countable_occupation_null_all_horizons hB hBmeas hBcont F x hF hx
      (countable_singleton c)

/-- A finite contact menu is a special case, on the same all-horizon event. -/
theorem ae_path_finite_occupation_null_all_horizons (K : Finset ℝ) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, timeMeasure_T T {t | X t ω ∈ K} = 0 :=
  ae_path_countable_occupation_null_all_horizons hB hBmeas hBcont F x hF hx
    K.finite_toSet.countable

end ItoPort.CIRSingletonOccupation
