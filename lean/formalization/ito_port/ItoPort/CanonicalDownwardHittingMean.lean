import ItoPort.CIRBiasIto
import ItoPort.AugmentedStoppedIto
import ItoPort.CanonicalDownwardClockTail
import ItoPort.SublinearSurvivalLimit

/-!
# Actual downward first-hit expectations for the constructed CIR process

The target is the first hit of the lower closed half-line, attained at its
positive boundary by continuity. The finite-horizon identity uses the actual
CIR bias Ito class and bounded stopping. Finiteness follows from positivity
of the downward Green clock. The terminal limit uses its proved sublinear
growth on the shrinking survival event, not a false inference of uniform
integrability from bounded state first moments.
-/

noncomputable section
namespace ItoPort.CanonicalDownwardHittingMean
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

/-- The actual first hit of the lower closed half-line. -/
def firstHit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (b : ℝ) : Ω → WithTop ℝ≥0 :=
  hittingAfter X (Iic b) 0

def stoppedState {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (b : ℝ) : ℝ≥0 → Ω → ℝ :=
  stoppedProcess X (firstHit X b)

section Geometry
variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {b : ℝ}

theorem above_before_hit {t : ℝ≥0} {ω : Ω}
    (ht : (t : WithTop ℝ≥0) < firstHit X b ω) : b < X t ω := by
  exact lt_of_not_ge (notMem_of_lt_hittingAfter ht bot_le)

theorem state_ge_until_hit (hcont : ∀ ω, Continuous fun t => X t ω)
    {t : ℝ≥0} {ω : Ω} (hinit : b ≤ X 0 ω)
    (ht : (t : WithTop ℝ≥0) ≤ firstHit X b ω) : b ≤ X t ω := by
  by_cases hz : t = 0
  · simpa only [hz] using hinit
  have hp : 0 < t := pos_iff_ne_zero.mpr hz
  have hc : IsClosed {s : ℝ≥0 | b ≤ X s ω} := isClosed_Ici.preimage (hcont ω)
  have hs : Iio t ⊆ {s : ℝ≥0 | b ≤ X s ω} := by
    intro s hst
    exact (above_before_hit ((WithTop.coe_lt_coe.mpr hst).trans_le ht)).le
  apply closure_minimal hs hc
  rw [closure_Iio' (α := ℝ≥0) ⟨0, hp⟩]
  exact (show t ≤ t from le_rfl)

theorem finite_hit_eq_lower (hcont : ∀ ω, Continuous fun t => X t ω)
    {t : ℝ≥0} {ω : Ω} (hinit : b ≤ X 0 ω)
    (ht : firstHit X b ω = (t : WithTop ℝ≥0)) : X t ω = b := by
  exact le_antisymm
    (ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_Iic hcont ht)
    (state_ge_until_hit hcont hinit ht.symm.le)

theorem stopped_eq_at_cap (T : ℝ≥0) (ω : Ω) :
    stoppedState X b T ω = X (StoppingApproximation.cap T (firstHit X b) ω) ω := by
  simp only [stoppedState, stoppedProcess, StoppingApproximation.cap, min_comm]

theorem stopped_eq_lower (hcont : ∀ ω, Continuous fun t => X t ω)
    {T : ℝ≥0} {ω : Ω} (hinit : b ≤ X 0 ω)
    (ht : firstHit X b ω ≤ (T : WithTop ℝ≥0)) : stoppedState X b T ω = b := by
  have hn : firstHit X b ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ht
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hn
  have hsT : s ≤ T := WithTop.coe_le_coe.mp (hs.trans_le ht)
  rw [stopped_eq_at_cap, StoppingApproximation.cap_of_coe _ _ hs.symm, min_eq_left hsT]
  exact finite_hit_eq_lower hcont hinit hs.symm

theorem stopped_eq_original {T : ℝ≥0} {ω : Ω}
    (ht : (T : WithTop ℝ≥0) ≤ firstHit X b ω) : stoppedState X b T ω = X T ω := by
  simp only [stoppedState, stoppedProcess, min_eq_left ht, WithTop.untopA, WithTop.untopD_coe]

theorem stopped_ge_lower (hcont : ∀ ω, Continuous fun t => X t ω)
    {ω : Ω} (hinit : b ≤ X 0 ω) (T : ℝ≥0) : b ≤ stoppedState X b T ω := by
  by_cases ht : firstHit X b ω ≤ (T : WithTop ℝ≥0)
  · rw [stopped_eq_lower hcont hinit ht]
  · rw [stopped_eq_original (le_of_not_ge ht)]
    exact (above_before_hit (lt_of_not_ge ht)).le

theorem firstHit_eq_singleton (hcont : ∀ ω, Continuous fun t => X t ω)
    (hinit : ∀ ω, b ≤ X 0 ω) : firstHit X b = hittingAfter X {b} 0 := by
  funext ω
  apply le_antisymm
  · exact hittingAfter_apply_anti X 0 ω (fun y hy => le_of_eq hy)
  · by_cases ht : firstHit X b ω = ⊤
    · simp only [ht, le_top]
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← ht]
    exact hittingAfter_le_of_mem bot_le (finite_hit_eq_lower hcont (hinit ω) ht.symm)

end Geometry

section Constructed
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x) (b : ℝ) (hb : 0 < b) (hbx : b < x)
local notation "S" => CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx
local notation "τ" => firstHit X b
local notation "Y" => stoppedState X b
local notation "f" => CanonicalEntryClock.down F b

include hb hbx

omit hb hbx in
theorem hit_isStoppingTime : IsStoppingTime (augFiltration (μ := μ) hBmeas) τ := by
  have h := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime («X» := X) (A := Iic b)
    isClosed_Iic (S).adapted (S).continuous (isStoppingTime_const (augFiltration (μ := μ) hBmeas) (0 : ℝ≥0))
  have he : ThresholdHittingPolicy.hitAfterStopping X (Iic b)
      (fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0)) = firstHit X b := by
    funext ω
    exact ThresholdHittingPolicy.hitAfterStopping_of_coe (Iic b) rfl
  rw [he] at h
  exact h

omit hb hbx in
theorem hit_measurable : Measurable τ := by
  have ht := hit_isStoppingTime hB hBmeas hBcont F x hF hx b
  exact ht.measurable.mono ht.measurableSpace_le le_rfl

theorem stopped_state_bounds (T : ℝ≥0) (ω : Ω) :
    b ≤ Y T ω ∧ Y T ω ≤ X T ω + b := by
  have hi : b ≤ X 0 ω := by rw [CIRUnclippedPath.process_zero]; exact hbx.le
  refine ⟨stopped_ge_lower (S).continuous hi T, ?_⟩
  by_cases ht : τ ω ≤ (T : WithTop ℝ≥0)
  · rw [stopped_eq_lower («X» := X) (S).continuous hi ht]
    have hp : 0 < X T ω := (S).positive T ω
    linarith
  · rw [stopped_eq_original (le_of_not_ge ht)]
    linarith

omit hb hbx in
theorem stopped_state_measurable (T : ℝ≥0) : Measurable (Y T) := by
  have hm := ((S).adapted.stoppedProcess (S).continuous
    (hit_isStoppingTime hB hBmeas hBcont F x hF hx b) T).measurable
  exact hm.mono ((augFiltration (μ := μ) hBmeas).le T) le_rfl

theorem stopped_clock_integrable (T : ℝ≥0) : Integrable (fun ω => f (Y T ω)) μ := by
  obtain ⟨K, hK, hbound⟩ := CanonicalEntryClock.down_bounds hF hb
  apply ((((S).integrable T).add (integrable_const b)).const_mul K).mono'
    (((CanonicalEntryClock.down_C1 hF hb).continuous.measurable).comp
      (stopped_state_measurable hB hBmeas hBcont F x hF hx b T)).aestronglyMeasurable
  filter_upwards with ω
  obtain ⟨hlo, hhi⟩ := stopped_state_bounds hB hBmeas hBcont F x hF hx b hb hbx T ω
  rw [Real.norm_eq_abs]
  apply (hbound _).2.trans
  rw [abs_of_pos (hb.trans_le hlo)]
  exact mul_le_mul_of_nonneg_left hhi hK

omit hbx in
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
    exact CanonicalEntryClock.down_generator hF hb
      (above_before_hit ((WithTop.coe_lt_coe.mpr hsc).trans_le hcτ))
  rw [integral_congr_ae he]
  simp [integral_const, timeMeasure_T, measureReal_def, timeMeasure_Ioc, c]

omit hbx in
/-- The actual common-event Ito formula can be evaluated at the bounded random
cap; its genuine stopped noise is integrable and centered. -/
theorem expected_stopped_clock (T : ℝ≥0) :
    (∫ ω, f (Y T ω) ∂μ) = f x - ∫ ω, (StoppingApproximation.cap T τ ω : ℝ) ∂μ := by
  obtain ⟨K, hK, hbound⟩ := CanonicalEntryClock.down_bounds hF hb
  obtain ⟨C, hC, hgen⟩ := CanonicalEntryClock.down_generator_bound hF hb
  let hf : ContDiffOn ℝ 1 f (Ioi 0) := (CanonicalEntryClock.down_C1 hF hb).contDiffOn
  have hf2 : ContDiffOn ℝ 2 f (Ioi 0 \ ({b} : Set ℝ)) := by
    intro y hy
    exact (CanonicalEntryClock.down_C2 hF hb
      (by simpa only [mem_singleton_iff] using hy.2)).contDiffWithinAt
  let φ := CIRBiasIto.rawClass hB hBmeas hBcont F x hF hx hf hK (fun y _ => (hbound y).1) T
  have hformula := CIRBiasIto.formula_actual_generator hB hBmeas hBcont F x hF hx
    hf hK (fun y _ => (hbound y).1) {b} (by simpa only [Finset.coe_singleton] using hf2) hC
    (fun y hy hne => hgen y hy (by simpa only [Finset.mem_singleton] using hne)) T
  have hτ := hit_isStoppingTime hB hBmeas hBcont F x hF hx b
  have hnoise := AugmentedStoppedIto.stopped_integrable_centered hB T hBmeas hBcont
    (StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hτ)
    (StoppingApproximation.cap_le T τ) φ
  let M : Ω → ℝ := fun ω => itoContinuousMod T hBmeas φ (StoppingApproximation.cap T τ ω) ω
  have he : (fun ω => f (Y T ω)) =ᵐ[μ]
      fun ω => f x - (StoppingApproximation.cap T τ ω : ℝ) + M ω := by
    filter_upwards [hformula] with ω hω
    have ht := hω (StoppingApproximation.cap T τ ω) (StoppingApproximation.cap_le T τ ω)
    change f (X (StoppingApproximation.cap T τ ω) ω) = f x +
      (∫ s, GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T (StoppingApproximation.cap T τ ω)) + M ω at ht
    rw [generator_integral_at_cap hB hBmeas hBcont F x hF hx b hb T ω] at ht
    rw [stopped_eq_at_cap]
    simpa only [sub_eq_add_neg] using ht
  have hcap := StoppingTimeFiniteMean.integrable_cap (μ := μ)
    (hit_measurable hB hBmeas hBcont F x hF hx b) T
  have hiM : Integrable M μ := hnoise.1
  have hzero : (∫ ω, M ω ∂μ) = 0 := hnoise.2
  have hiC : Integrable (fun ω => f x - (StoppingApproximation.cap T τ ω : ℝ)) μ :=
    (integrable_const _).sub hcap
  rw [integral_congr_ae he, integral_add hiC hiM,
    integral_sub (integrable_const _) hcap, hzero]
  simp

/-- Nonnegativity of the centered Green clock gives one bound for all finite
caps, before finiteness of the hitting time is known. -/
theorem cap_expectation_le_green (T : ℝ≥0) :
    (∫ ω, (StoppingApproximation.cap T τ ω : ℝ) ∂μ) ≤ GreenPoisson.downward F b x := by
  have hn : 0 ≤ ∫ ω, f (Y T ω) - f b ∂μ := by
    apply integral_nonneg
    intro ω
    change 0 ≤ f (Y T ω) - f b
    rw [CanonicalDownwardClockTail.clock_difference hF hb
      (stopped_state_bounds hB hBmeas hBcont F x hF hx b hb hbx T ω).1]
    exact CanonicalDownwardClockTail.downward_nonneg hF hb
      (stopped_state_bounds hB hBmeas hBcont F x hF hx b hb hbx T ω).1
  rw [integral_sub (stopped_clock_integrable hB hBmeas hBcont F x hF hx b hb hbx T)
    (integrable_const _), integral_const, probReal_univ, one_smul,
    expected_stopped_clock hB hBmeas hBcont F x hF hx b hb T] at hn
  rw [← CanonicalDownwardClockTail.clock_difference hF hb hbx.le]
  linarith

/-- The almost-sure finite hit and true L1 time follow from the actual finite
clock estimates; neither is assumed in the terminal limit. -/
theorem hit_finite_integrable :
    (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧ Integrable (StoppingTimeFiniteMean.realTime τ) μ ∧
      (∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) ≤ GreenPoisson.downward F b x ∧
      Tendsto (fun n : ℕ => ∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ)
        atTop (𝓝 (∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ)) :=
  StoppingTimeFiniteMean.finite_mean_of_cap_bound
    (hit_measurable hB hBmeas hBcont F x hF hx b)
    (fun n => cap_expectation_le_green hB hBmeas hBcont F x hF hx b hb hbx n)

/-- The unbounded stopped state is handled through a genuinely sublinear
clock on the shrinking survival event, using deterministic-time first moments. -/
theorem stopped_clock_centered_mean_tendsto_zero :
    Tendsto (fun n : ℕ => ∫ ω, f (Y (n : ℝ≥0) ω) - f b ∂μ) atTop (𝓝 0) := by
  have hm := hit_measurable hB hBmeas hBcont F x hF hx b
  have hf := (hit_finite_integrable hB hBmeas hBcont F x hF hx b hb hbx).1
  let τE : Ω → ℝ≥0∞ := fun ω => τ ω
  apply SublinearSurvivalLimit.integral_tendsto_zero («τ» := τE) hm hf
    («X» := fun n : ℕ => X (n : ℝ≥0)) (M := max 1 x)
    (fun n => (S).integrable n)
    (fun n => (stopped_clock_integrable hB hBmeas hBcont F x hF hx b hb hbx n).sub (integrable_const _))
  · intro n
    exact ae_of_all _ fun ω => by
      change 0 ≤ f (Y (n : ℝ≥0) ω) - f b
      rw [CanonicalDownwardClockTail.clock_difference hF hb
        (stopped_state_bounds hB hBmeas hBcont F x hF hx b hb hbx n ω).1]
      exact CanonicalDownwardClockTail.downward_nonneg hF hb
        (stopped_state_bounds hB hBmeas hBcont F x hF hx b hb hbx n ω).1
  · intro n
    have he : (fun ω => |X (n : ℝ≥0) ω|) = X (n : ℝ≥0) :=
      funext fun ω => abs_of_pos ((S).positive n ω)
    have hh : (∫ ω, |X (n : ℝ≥0) ω| ∂μ) ≤ max 1 x := (S).uniform_abs_mean n
    simpa only [he] using hh
  · intro ε he
    obtain ⟨C, hC, hbound⟩ := CanonicalDownwardClockTail.clock_small_linear_bound hF hb he
    refine ⟨C, hC, fun n => ae_of_all _ fun ω => ?_⟩
    have hi : b ≤ X 0 ω := by rw [CIRUnclippedPath.process_zero]; exact hbx.le
    change f (Y (n : ℝ≥0) ω) - f b ≤ ε * X (n : ℝ≥0) ω +
      C * SublinearSurvivalLimit.survival τE n ω
    by_cases ht : τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
    · rw [stopped_eq_lower («X» := X) (S).continuous hi ht, sub_self]
      have hn := SublinearSurvivalLimit.survival_nonneg τE n ω
      have hp : 0 < X (n : ℝ≥0) ω := (S).positive n ω
      positivity
    · have hlt := lt_of_not_ge ht
      rw [stopped_eq_original hlt.le]
      have hs : SublinearSurvivalLimit.survival τE n ω = 1 := by
        have hmem : ω ∈ {ω | (n : ℝ≥0∞) < τE ω} := hlt
        exact Set.indicator_of_mem hmem (fun _ => (1 : ℝ))
      rw [hs, mul_one]
      exact hbound _ (above_before_hit hlt).le

/-- Exact expected first downward hit for the actual positive CIR realization.
There is no hitting-time, renewal, finiteness, or terminal UI premise. -/
theorem firstHit_finite_mean :
    (∀ᵐ ω ∂μ, τ ω ≠ ⊤) ∧ Integrable (StoppingTimeFiniteMean.realTime τ) μ ∧
      (∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) = GreenPoisson.downward F b x := by
  obtain ⟨hf, hi, _, hlim⟩ := hit_finite_integrable hB hBmeas hBcont F x hF hx b hb hbx
  refine ⟨hf, hi, ?_⟩
  have hterm := stopped_clock_centered_mean_tendsto_zero hB hBmeas hBcont F x hF hx b hb hbx
  have he (n : ℕ) : (∫ ω, f (Y (n : ℝ≥0) ω) - f b ∂μ) =
      GreenPoisson.downward F b x - ∫ ω, (StoppingApproximation.cap (n : ℝ≥0) τ ω : ℝ) ∂μ := by
    rw [integral_sub (stopped_clock_integrable hB hBmeas hBcont F x hF hx b hb hbx n)
      (integrable_const _), integral_const, probReal_univ, one_smul,
      expected_stopped_clock hB hBmeas hBcont F x hF hx b hb n,
      ← CanonicalDownwardClockTail.clock_difference hF hb hbx.le]
    ring
  have hlim' := (tendsto_const_nhds (x := GreenPoisson.downward F b x)).sub hlim
  have hz : GreenPoisson.downward F b x - ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ = 0 :=
    tendsto_nhds_unique hlim' (by simpa only [he] using hterm)
  linarith

/-- Extended expectation identifies the same nonnegative Green quantity. -/
theorem firstHit_lintegral_eq :
    (∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ) = ENNReal.ofReal (GreenPoisson.downward F b x) := by
  obtain ⟨hf, hi, he⟩ := firstHit_finite_mean hB hBmeas hBcont F x hF hx b hb hbx
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (StoppingTimeFiniteMean.realTime_nonneg τ))]
  apply lintegral_congr_ae
  filter_upwards [hf] with ω hω
  exact (ENNReal.ofReal_toReal hω).symm

end Constructed
end ItoPort.CanonicalDownwardHittingMean
