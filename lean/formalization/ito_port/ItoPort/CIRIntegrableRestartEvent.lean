import ItoPort.CIRCanonicalMarkMoments
import ItoPort.CIRExitTrialReturnReward

/-! Signed and absolute Green rewards after a fixed state on a stopped event.
The event may select one endpoint of a two-sided exit. Within-cycle branch
and reward dependence is retained throughout the actual expectation formula.
-/
noncomputable section
namespace ItoPort.CIRIntegrableRestartEvent
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology
open CIRIntegrableRegenerativeMarks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

theorem mark_eq_canonical_on_hit {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a →
      mark (S).process f τ (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω =
        canonicalMark F a hF ha b f (fun t => BrownianStoppingRestartAE.future (B := B) τ t ω) := by
  let ρ := ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ
  let W : Ω → ℝ≥0 → ℝ := fun ω t => BrownianStoppingRestartAE.future (B := B) τ t ω
  filter_upwards [CIRExitTrialCycles.hitAfter_eq_add_on_hit hBF hcont hnull F x hF hx hτ hfinite ha b,
    CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F x hF hx hτ hfinite ha b hb,
    CIRStoppingRestartEvent.path_identification_on_hit hBF hcont hnull F x hF hx hτ hfinite ha]
    with ω he hρ hp hh
  specialize he hh
  specialize hρ hh
  specialize hp hh
  let s := BrownianStoppingRestartAE.finiteTime τ ω
  have hc : CIRRegenerativeTimes.canonicalHit F a hF ha b (W ω) ≠ ⊤ := by
    intro hc
    rw [hc, add_top] at he
    exact hρ he
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hc
  have hρeq : ρ ω = ((s + t : ℝ≥0) : WithTop ℝ≥0) := by
    change ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ ω = _
    rw [he]
    change (s : WithTop ℝ≥0) + CIRRegenerativeTimes.canonicalHit F a hF ha b (W ω) = _
    rw [← ht, ← WithTop.coe_add]
  have hlen : StoppingTimeFiniteMean.realTime ρ ω - StoppingTimeFiniteMean.realTime τ ω = (t : ℝ) := by
    change (((ρ ω).untopD 0 : ℝ≥0) : ℝ) - (s : ℝ) = (t : ℝ)
    rw [hρeq, WithTop.untopD_coe, NNReal.coe_add]
    ring
  have hY (g : ℝ → ℝ) (hg : Continuous g) : CIRCycleOccupation.atStop (rate (S).process g) ρ ω -
      CIRCycleOccupation.atStop (rate (S).process g) τ ω =
      CIRCycleOccupation.atStop (rate (CIRLampertiFunctional.canonical F a hF ha).process g)
        (CIRRegenerativeTimes.canonicalHit F a hF ha b) (W ω) := by
    rw [CIRCycleOccupation.atStop_eq_integral, CIRCycleOccupation.atStop_eq_integral,
      CIRCycleOccupation.atStop_eq_integral, hρeq, WithTop.untopD_coe, ← ht, WithTop.untopD_coe]
    have hadd := CIRCycleOccupation.primitive_add
      (rate_continuous (S).continuous g hg) s t ω
    change (∫ r, rate (S).process g r ω ∂timeMeasure_T (s + t)) =
      (∫ r, rate (S).process g r ω ∂timeMeasure_T s) +
        ∫ r, rate (S).process g (s + r) ω ∂timeMeasure_T t at hadd
    change (∫ r, rate (S).process g r ω ∂timeMeasure_T (s + t)) -
      (∫ r, rate (S).process g r ω ∂timeMeasure_T s) = _
    rw [hadd, add_sub_cancel_left]
    apply integral_congr_ae
    exact ae_of_all _ fun r => congrArg g (hp r)
  have hcanonL : StoppingTimeFiniteMean.realTime (CIRRegenerativeTimes.canonicalHit F a hF ha b)
      (W ω) = (t : ℝ) := by
    change (((CIRRegenerativeTimes.canonicalHit F a hF ha b (W ω)).untopD 0 : ℝ≥0) : ℝ) = _
    rw [← ht, WithTop.untopD_coe]
  apply Prod.ext
  · exact hlen.trans hcanonL.symm
  · exact Prod.ext (hY f hf) (hY (fun y => |f y|) hf.abs)

theorem expected_observable_on_event {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hhit : ∀ᵐ ω ∂μ, ω ∈ A → (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a)
    (π : Mark → ℝ) (hπ : Measurable π)
    (hπi : Integrable (fun w => π (canonicalMark F a hF ha b f w)) gaussianLimit) :
    Integrable (A.indicator (fun ω => π (mark (S).process f τ
      (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω))) μ ∧
      (∫ ω, A.indicator (fun ω => π (mark (S).process f τ
        (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω)) ω ∂μ) =
        μ.real A * ∫ w, π (canonicalMark F a hF ha b f w) ∂gaussianLimit := by
  classical
  let W := fun ω t => BrownianStoppingRestartAE.future (B := B) τ t ω
  let Y := fun ω => π (canonicalMark F a hF ha b f (W ω))
  have hW := BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hfinite
  have hP := hπ.comp (canonicalMark_measurable F a hF ha b f hf)
  have hYi : Integrable Y μ := hW.integrable_comp hπi
  have hAm : MeasurableSet A := hτ.measurableSpace_le _ hA
  have he : A.indicator (fun ω => π (mark (S).process f τ
      (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω)) =ᵐ[μ] A.indicator Y := by
    filter_upwards [mark_eq_canonical_on_hit hBF hcont hnull F x hF hx hτ hfinite ha b hb f hf,
      hhit] with ω he hh
    by_cases hm : ω ∈ A
    · simp only [indicator_of_mem hm]
      exact congrArg π (he (hh hm))
    · simp only [indicator_of_notMem hm]
  have hZi : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hAm
  have hZm : Measurable[hτ.measurableSpace] (A.indicator (fun _ : Ω => (1 : ℝ))) :=
    measurable_const.indicator hA
  have hind : IndepFun (A.indicator (fun _ : Ω => (1 : ℝ))) Y μ :=
    (BrownianStoppingRestartAE.indepFun_future hBF hcont hnull hτ hfinite hZm).comp
      measurable_id hP
  refine ⟨(hYi.indicator hAm).congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have hp : A.indicator Y = fun ω => A.indicator (fun _ : Ω => (1 : ℝ)) ω * Y ω := by
    funext ω
    by_cases hm : ω ∈ A <;> simp [hm]
  rw [hp, hind.integral_fun_mul_eq_mul_integral hZi.aestronglyMeasurable hYi.aestronglyMeasurable,
    integral_indicator_const _ hAm]
  have hmean : (∫ ω, Y ω ∂μ) = ∫ w, π (canonicalMark F a hF ha b f w) ∂gaussianLimit :=
    hW.integral_comp hP.aestronglyMeasurable
  rw [hmean]
  simp

/-- The actual signed occupation after an endpoint event has the Green mean
times the endpoint probability, with genuine L1 proved at the same time. -/
theorem reward_on_event {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) (hi : Integrable f (GammaMeasure.law F)) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hhit : ∀ᵐ ω ∂μ, ω ∈ A → (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a) :
    Integrable (A.indicator (fun ω => (mark (S).process f τ
      (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω).2.1)) μ ∧
      (∫ ω, A.indicator (fun ω => (mark (S).process f τ
        (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω).2.1) ω ∂μ) =
        μ.real A * CIRIntegrableFirstHitMarks.greenReward F a b f := by
  have hm := CIRCanonicalMarkMoments.integrable hBF hcont hnull F a hF ha b hb f hf hi
  have he := expected_observable_on_event hBF hcont hnull F x hF hx hτ hfinite ha hb f hf
    hA hhit (fun v => v.2.1) measurable_snd.fst hm.snd.fst
  rw [(CIRCanonicalMarkMoments.means hBF hcont hnull F a hF ha b hb f hf hi).2.1] at he
  exact he

theorem variation_on_event {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : Continuous f) (hi : Integrable f (GammaMeasure.law F)) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hhit : ∀ᵐ ω ∂μ, ω ∈ A → (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a) :
    Integrable (A.indicator (fun ω => (mark (S).process f τ
      (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω).2.2)) μ ∧
      (∫ ω, A.indicator (fun ω => (mark (S).process f τ
        (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω).2.2) ω ∂μ) =
        μ.real A * CIRIntegrableFirstHitMarks.greenReward F a b (fun y => |f y|) :=
  reward_on_event hBF hcont hnull F x hF hx hτ hfinite ha hb (fun y => |f y|)
    hf.abs hi.abs hA hhit

end ItoPort.CIRIntegrableRestartEvent
