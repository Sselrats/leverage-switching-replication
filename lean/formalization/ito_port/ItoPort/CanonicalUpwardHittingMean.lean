import ItoPort.CIRBiasIto
import ItoPort.AugmentedStoppedIto
import ItoPort.CIRStoppedCoefficients
import ItoPort.CanonicalEntryClock
import ItoPort.StoppingTimeFiniteMean

/-!
# Actual upward first-hit expectations for the constructed CIR process

The stopping time is defined from the actual continuous positive state.
Bounded stopping is applied to the actual bias Ito class, not assumed as an
optional-sampling or mean-hitting-time identity. Finiteness is proved before
interpreting a real-valued representative of the possibly infinite time.
-/

noncomputable section
namespace ItoPort.CanonicalUpwardHittingMean
open MeasureTheory ProbabilityTheory Set Filter Switching
open CIRExitTimes MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

/-- The literal first hit of the upper state level. -/
def firstHit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (b : ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter X {b} 0

/-- Positivity excludes the lower boundary zero, so exit from `(0,b)` is
exactly first hitting of the singleton `{b}`. -/
theorem firstHit_eq_exitTime {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {b : ℝ}
    (hcont : ∀ ω, Continuous fun t => X t ω) (hpos : ∀ t ω, 0 < X t ω)
    (hinit : ∀ ω, X 0 ω < b) : firstHit X b = exitTime 0 b X := by
  funext ω
  apply le_antisymm
  · by_cases ht : exitTime 0 b X ω = ⊤
    · simp only [ht, le_top]
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
    have hb := finite_exit_boundary hcont ⟨hpos 0 ω, hinit ω⟩ ht.symm
    have hhit : X t ω = b := hb.resolve_left (ne_of_gt (hpos t ω))
    rw [← ht]
    exact hittingAfter_le_of_mem bot_le hhit
  · apply hittingAfter_apply_anti X 0 ω
    intro y hy
    exact Or.inr (le_of_eq hy.symm)

/-- The bounded-slope upward clock has the literal Green increment. -/
theorem clock_difference {F x b : ℝ} (hF : 1 < F) (hx : 0 < x) (hxb : x ≤ b) :
    CanonicalEntryClock.up F b x - CanonicalEntryClock.up F b b = GreenPoisson.upward F b x := by
  have hb := hx.trans_le hxb
  have hi := GreenPoisson.upwardDensity_intervalIntegrable hF hx hb
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := x) (b := b) (f := CanonicalEntryClock.up F b)
    (f' := fun y => -GreenPoisson.upwardDensity F y)
    (fun y hy => by
      rw [uIcc_of_le hxb] at hy
      simpa only [GreenPoisson.upwardDensity, neg_div] using
        CanonicalEntryClock.up_hasDerivAt hF (hx.trans_le hy.1) hy.2) hi.neg
  rw [intervalIntegral.integral_neg] at he
  change -(GreenPoisson.upward F b x) = _ at he
  linarith

section Constructed
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x) (b : ℝ) (hxb : x < b)
local notation "S" => CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx
local notation "τ" => exitTime 0 b X
local notation "Y" => stoppedState 0 b X
local notation "f" => CanonicalEntryClock.up F b
include hxb

theorem hit_isStoppingTime : IsStoppingTime (augFiltration (μ := μ) hBmeas) (firstHit X b) := by
  rw [firstHit_eq_exitTime («X» := X) (S).continuous (S).positive (fun ω => by rw [CIRUnclippedPath.process_zero]; exact hxb)]
  exact exitTime_isStoppingTime 0 b (S).adapted (S).continuous

theorem stopped_state_bounds (T : ℝ≥0) (ω : Ω) : 0 < Y T ω ∧ Y T ω ≤ b := by
  constructor
  · rw [CIRStoppedCoefficients.stoppedState_eq_at_cap]
    exact (S).positive _ ω
  · exact (stoppedState_mem_Icc (S).continuous
      (show X 0 ω ∈ Icc 0 b by rw [CIRUnclippedPath.process_zero]; exact ⟨hx.le, hxb.le⟩) T).2

/-- A finite upper exit is attained at `b`, never at the unattainable zero
boundary of the already constructed strictly positive process. -/
theorem stopped_state_eq_upper {T : ℝ≥0} {ω : Ω}
    (ht : τ ω ≤ (T : WithTop ℝ≥0)) : Y T ω = b := by
  have he := stoppedState_boundary_of_exit_le (S).continuous
    (show X 0 ω ∈ Ioo 0 b by rw [CIRUnclippedPath.process_zero]; exact ⟨hx, hxb⟩) ht
  exact he.resolve_left (ne_of_gt (stopped_state_bounds hB hBmeas hBcont F x hF hx b hxb T ω).1)

omit hxb in
/-- The only endpoint of the capped time integral has zero time measure;
strictly before it the actual generator of the clock is exactly `-1`. -/
theorem generator_integral_at_cap (T : ℝ≥0) (ω : Ω) :
    (∫ s, GeneratorIdentity.generator F f (X s ω)
      ∂timeMeasure_T (StoppingApproximation.cap T τ ω)) =
        -(StoppingApproximation.cap T τ ω : ℝ) := by
  let c := StoppingApproximation.cap T τ ω
  have hcτ : (c : WithTop ℝ≥0) ≤ τ ω := by
    rw [StoppingApproximation.coe_cap]
    exact min_le_left _ _
  have hn : ∀ᵐ s ∂timeMeasure, s ≠ c := by
    rw [ae_iff]
    simpa using timeMeasure_singleton c
  have he : (fun s => GeneratorIdentity.generator F f (X s ω)) =ᵐ[timeMeasure_T c]
      fun _ => (-1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hn] with s hs hne
    have hsc : s < c := lt_of_le_of_ne hs.2 hne
    have hstate := inside_before_exit ((WithTop.coe_lt_coe.mpr hsc).trans_le hcτ)
    exact CanonicalEntryClock.up_generator hF hstate.1 hstate.2
  rw [integral_congr_ae he]
  simp [integral_const, timeMeasure_T, measureReal_def, timeMeasure_Ioc, c]

/-- The actual stopped clock is integrable by its compact state range. -/
theorem stopped_clock_integrable (T : ℝ≥0) : Integrable (fun ω => f (Y T ω)) μ := by
  obtain ⟨K, hK, hbound⟩ := CanonicalEntryClock.up_bounds hF (hx.trans hxb).le
  have hYm : Measurable (Y T) := ((stoppedState_stronglyAdapted 0 b (S).adapted (S).continuous T).mono
    ((augFiltration (μ := μ) hBmeas).le T)).measurable
  apply (integrable_const (K * b)).mono'
    ((CanonicalEntryClock.up_C1 hF b).continuous.measurable.comp hYm).aestronglyMeasurable
  filter_upwards with ω
  have hh := stopped_state_bounds hB hBmeas hBcont F x hF hx b hxb T ω
  rw [Real.norm_eq_abs]
  exact (hbound _).2.trans (by rw [abs_of_pos hh.1]; exact mul_le_mul_of_nonneg_left hh.2 hK)

omit hxb in
private theorem cap_integrable (T : ℝ≥0) :
    Integrable (fun ω => (StoppingApproximation.cap T τ ω : ℝ)) μ := by
  have ht : IsStoppingTime (augFiltration (μ := μ) hBmeas) τ :=
    exitTime_isStoppingTime 0 b (S).adapted (S).continuous
  exact StoppingTimeFiniteMean.integrable_cap (ht.measurable.mono ht.measurableSpace_le le_rfl) T

/-- Actual finite-horizon Ito plus the proved bounded-stopping identity
supply the stopped Poisson expectation, with no optional-sampling premise. -/
theorem expected_stopped_clock (T : ℝ≥0) :
    (∫ ω, f (Y T ω) ∂μ) = f x - ∫ ω, (StoppingApproximation.cap T τ ω : ℝ) ∂μ := by
  obtain ⟨K, hK, hbound⟩ := CanonicalEntryClock.up_bounds hF (hx.trans hxb).le
  obtain ⟨C, hC, hgen⟩ := CanonicalEntryClock.up_generator_bound hF (hx.trans hxb).le
  let hf : ContDiffOn ℝ 1 f (Ioi 0) := (CanonicalEntryClock.up_C1 hF b).contDiffOn
  have hf2 : ContDiffOn ℝ 2 f (Ioi 0 \ ({b} : Set ℝ)) := by
    intro y hy
    exact (CanonicalEntryClock.up_C2 hF hy.1 (by simpa only [mem_singleton_iff] using hy.2)).contDiffWithinAt
  let φ := CIRBiasIto.rawClass hB hBmeas hBcont F x hF hx hf hK (fun y _ => (hbound y).1) T
  have hformula := CIRBiasIto.formula_actual_generator hB hBmeas hBcont F x hF hx
    hf hK (fun y _ => (hbound y).1) {b} (by simpa only [Finset.coe_singleton] using hf2) hC
    (fun y hy hne => hgen y hy (by simpa only [Finset.mem_singleton] using hne)) T
  have hτ : IsStoppingTime (augFiltration (μ := μ) hBmeas) τ :=
    exitTime_isStoppingTime 0 b (S).adapted (S).continuous
  have hnoise := AugmentedStoppedIto.stopped_integrable_centered hB T hBmeas hBcont
    (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hτ)
    (StoppingApproximation.cap_le T τ) φ
  let M : Ω → ℝ := fun ω => itoContinuousMod T hBmeas φ (StoppingApproximation.cap T τ ω) ω
  have he : (fun ω => f (Y T ω)) =ᵐ[μ]
      fun ω => f x - (StoppingApproximation.cap T τ ω : ℝ) + M ω := by
    filter_upwards [hformula] with ω hω
    have ht := hω (StoppingApproximation.cap T τ ω) (StoppingApproximation.cap_le T τ ω)
    rw [generator_integral_at_cap hB hBmeas hBcont F x hF hx b T ω] at ht
    rw [CIRStoppedCoefficients.stoppedState_eq_at_cap]
    simpa only [sub_eq_add_neg] using ht
  have hcap := cap_integrable hB hBmeas hBcont F x hF hx b T
  have hiM : Integrable M μ := hnoise.1
  have hzero : (∫ ω, M ω ∂μ) = 0 := hnoise.2
  have hiC : Integrable (fun ω => f x - (StoppingApproximation.cap T τ ω : ℝ)) μ :=
    (integrable_const _).sub hcap
  rw [integral_congr_ae he, integral_add hiC hiM,
    integral_sub (integrable_const _) hcap, hzero]
  simp

/-- A single finite bound for all capped first-hit expectations follows from
bounded stopped states and the already proved clock identity. -/
theorem exists_cap_expectation_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0,
      (∫ ω, (StoppingApproximation.cap T τ ω : ℝ) ∂μ) ≤ C := by
  obtain ⟨K, hK, hbound⟩ := CanonicalEntryClock.up_bounds hF (hx.trans hxb).le
  have hb : 0 < b := hx.trans hxb
  refine ⟨2 * K * b, by positivity, fun T => ?_⟩
  have hi := stopped_clock_integrable hB hBmeas hBcont F x hF hx b hxb T
  have hlo : -K * b ≤ ∫ ω, f (Y T ω) ∂μ := by
    have he := integral_mono (integrable_const (-K * b)) hi (fun ω => ?_)
    · simpa only [integral_const, probReal_univ, one_smul] using he
    · have hh := stopped_state_bounds hB hBmeas hBcont F x hF hx b hxb T ω
      have hbnd : |f (Y T ω)| ≤ K * b := (hbound _).2.trans
        (by rw [abs_of_pos hh.1]; exact mul_le_mul_of_nonneg_left hh.2 hK)
      linarith [(abs_le.mp hbnd).1]
  have hfx : f x ≤ K * b := (le_abs_self _).trans ((hbound x).2.trans
    (by rw [abs_of_pos hx]; exact mul_le_mul_of_nonneg_left hxb.le hK))
  rw [expected_stopped_clock hB hBmeas hBcont F x hF hx b hxb T] at hlo
  linarith

/-- The actual exit is almost surely finite, and its total real representative
is integrable. This is a consequence of the stopped clock, not an assumption. -/
theorem exitTime_finite_mean :
    (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧
      Integrable (StoppingTimeFiniteMean.realTime τ) μ ∧
      Tendsto (fun n : ℕ => ∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ)
        atTop (𝓝 (∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ)) := by
  obtain ⟨C, _, hC⟩ := exists_cap_expectation_bound hB hBmeas hBcont F x hF hx b hxb
  have ht : IsStoppingTime (augFiltration (μ := μ) hBmeas) τ :=
    exitTime_isStoppingTime 0 b (S).adapted (S).continuous
  have hm : Measurable τ := ht.measurable.mono ht.measurableSpace_le le_rfl
  obtain ⟨hfinite, hi, _, htendsto⟩ :=
    StoppingTimeFiniteMean.finite_mean_of_cap_bound hm (fun n => hC n)
  exact ⟨hfinite, hi, htendsto⟩

/-- Once the actual upper hit is finite, the capped state is eventually
exactly the upper endpoint. -/
theorem stopped_state_eventually_eq_upper {ω : Ω} (hfinite : τ ω ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, Y (n : ℝ≥0) ω = b := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfinite
  obtain ⟨N, hN⟩ := exists_nat_ge s
  filter_upwards [eventually_ge_atTop N] with n hn
  apply stopped_state_eq_upper hB hBmeas hBcont F x hF hx b hxb
  rw [← hs]
  exact WithTop.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn))

/-- Bounded convergence of the terminal clock is obtained from the actual
stopped-state range and the proved almost-sure finiteness of the first hit. -/
theorem expected_stopped_clock_tendsto :
    Tendsto (fun n : ℕ => ∫ ω, f (Y (n : ℝ≥0) ω) ∂μ) atTop (𝓝 (f b)) := by
  obtain ⟨K, hK, hbound⟩ := CanonicalEntryClock.up_bounds hF (hx.trans hxb).le
  have hfinite := (exitTime_finite_mean hB hBmeas hBcont F x hF hx b hxb).1
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => f (Y (n : ℝ≥0) ω)) atTop (𝓝 (f b)) := by
    filter_upwards [hfinite] with ω hω
    apply tendsto_const_nhds.congr'
    exact (stopped_state_eventually_eq_upper hB hBmeas hBcont F x hF hx b hxb hω).mono
      (fun n hn => (congrArg f hn).symm)
  have hdom (n : ℕ) : ∀ᵐ ω ∂μ, ‖f (Y (n : ℝ≥0) ω)‖ ≤ K * b := by
    filter_upwards with ω
    have hh := stopped_state_bounds hB hBmeas hBcont F x hF hx b hxb n ω
    rw [Real.norm_eq_abs]
    exact (hbound _).2.trans
      (by rw [abs_of_pos hh.1]; exact mul_le_mul_of_nonneg_left hh.2 hK)
  simpa only [integral_const, probReal_univ, one_smul] using
    tendsto_integral_of_dominated_convergence (fun _ : Ω => K * b)
      (fun n => (stopped_clock_integrable hB hBmeas hBcont F x hF hx b hxb n).aestronglyMeasurable)
      (integrable_const _) hdom hlim

/-- The actual exit mean equals the analytic Green integral. -/
theorem expected_exitTime_eq :
    (∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) = GreenPoisson.upward F b x := by
  have hcap := (exitTime_finite_mean hB hBmeas hBcont F x hF hx b hxb).2.2
  have hclock := expected_stopped_clock_tendsto hB hBmeas hBcont F x hF hx b hxb
  have he (n : ℕ) : (∫ ω, f (Y (n : ℝ≥0) ω) ∂μ) +
      (∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ) = f x := by
    rw [expected_stopped_clock hB hBmeas hBcont F x hF hx b hxb]
    ring
  have hlim := hclock.add hcap
  simp only [he] at hlim
  have htotal : f x = f b + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  rw [← clock_difference hF hx hxb.le]
  linarith

/-- Literal first-hitting-time theorem for the actual constructed CIR process.
The infinite-time exceptional set is proved null before the real integral is
identified. No regeneration, Markov, or hitting-time expectation premise is used. -/
theorem firstHit_finite_mean :
    (∀ᵐ ω ∂μ, firstHit X b ω ≠ ⊤) ∧
      Integrable (StoppingTimeFiniteMean.realTime (firstHit X b)) μ ∧
      (∫ ω, StoppingTimeFiniteMean.realTime (firstHit X b) ω ∂μ) =
        ∫ y in x..b, GreenPoisson.cumulative F y / GreenPoisson.flux F y := by
  rw [firstHit_eq_exitTime («X» := X) (S).continuous (S).positive
    (fun ω => by rw [CIRUnclippedPath.process_zero]; exact hxb)]
  have hfin := exitTime_finite_mean hB hBmeas hBcont F x hF hx b hxb
  exact ⟨hfin.1, hfin.2.1, expected_exitTime_eq hB hBmeas hBcont F x hF hx b hxb⟩

/-- The extended nonnegative expectation also equals the same Green integral;
this statement does not use the real integral's convention on infinite times. -/
theorem firstHit_lintegral_eq :
    (∫⁻ ω, firstHit X b ω ∂μ) = ENNReal.ofReal (GreenPoisson.upward F b x) := by
  have hf := firstHit_finite_mean hB hBmeas hBcont F x hF hx b hxb
  have he : firstHit X b =ᵐ[μ]
      fun ω => (((firstHit X b ω).untopD 0 : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [hf.1] with ω hω
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hω
    rw [← ht, WithTop.untopD_coe]
    rfl
  rw [lintegral_congr_ae he,
    lintegral_coe_eq_integral (fun ω => (firstHit X b ω).untopD 0) hf.2.1]
  exact congrArg ENNReal.ofReal hf.2.2

end Constructed
end ItoPort.CanonicalUpwardHittingMean
