import ItoPort.CIRRegenerativeTimes

/-! Genuine first-hit means for the concrete Gaussian-space CIR path map. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRCanonicalHittingMean
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem finite_mean (F x : ℝ) (hF : 1 < F) (hx : 0 < x) (b : ℝ) (hb : 0 < b) :
    Integrable (StoppingTimeFiniteMean.realTime (CIRRegenerativeTimes.canonicalHit F x hF hx b))
      gaussianLimit ∧
    (∫ w, StoppingTimeFiniteMean.realTime (CIRRegenerativeTimes.canonicalHit F x hF hx b) w
      ∂gaussianLimit) = ActualCIRHittingMean.greenMean F x b := by
  let S := CIRLampertiFunctional.canonical F x hF hx
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · have he := (CanonicalUpwardHittingMean.firstHit_finite_mean
      isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian continuous_brownian
      F x hF hx b hxb).2
    change Integrable (StoppingTimeFiniteMean.realTime
      (CIRRegenerativeTimes.canonicalHit F x hF hx b)) gaussianLimit ∧
      (∫ w, StoppingTimeFiniteMean.realTime
        (CIRRegenerativeTimes.canonicalHit F x hF hx b) w ∂gaussianLimit) =
        Switching.GreenPoisson.upward F b x at he
    simpa only [ActualCIRHittingMean.greenMean, ite_eq_left hxb.le] using he
  · have he : CIRRegenerativeTimes.canonicalHit F x hF hx x = fun _ => 0 := by
      funext w
      apply le_antisymm
      · exact hittingAfter_le_of_mem bot_le (S.initial w)
      · exact bot_le
    rw [he]
    have hz : StoppingTimeFiniteMean.realTime (fun _ : (ℝ≥0 → ℝ) => 0) =
        fun _ => (0 : ℝ) := by
      funext w
      rfl
    rw [hz]
    refine ⟨integrable_const 0, ?_⟩
    simp [ActualCIRHittingMean.greenMean, Switching.GreenPoisson.upward]
  · have heq : CanonicalDownwardHittingMean.firstHit S.process b =
        CIRRegenerativeTimes.canonicalHit F x hF hx b :=
      CanonicalDownwardHittingMean.firstHit_eq_singleton S.continuous
        (fun w => by rw [S.initial]; exact hbx.le)
    rw [← heq]
    have he := (CanonicalDownwardHittingMean.firstHit_finite_mean
      isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian continuous_brownian
      F x hF hx b hb hbx).2
    change Integrable (StoppingTimeFiniteMean.realTime
      (CanonicalDownwardHittingMean.firstHit S.process b)) gaussianLimit ∧
      (∫ w, StoppingTimeFiniteMean.realTime
        (CanonicalDownwardHittingMean.firstHit S.process b) w ∂gaussianLimit) =
        Switching.GreenPoisson.downward F b x at he
    simpa only [ActualCIRHittingMean.greenMean, ite_eq_right hbx.not_ge] using he

theorem lintegral_eq (F x : ℝ) (hF : 1 < F) (hx : 0 < x) (b : ℝ) (hb : 0 < b) :
    (∫⁻ w, CIRRegenerativeTimes.canonicalHit F x hF hx b w ∂gaussianLimit) =
      ENNReal.ofReal (ActualCIRHittingMean.greenMean F x b) := by
  have he := finite_mean F x hF hx b hb
  rw [← he.2, ofReal_integral_eq_lintegral_ofReal he.1
    (ae_of_all _ (StoppingTimeFiniteMean.realTime_nonneg _))]
  apply lintegral_congr_ae
  filter_upwards [CIRRegenerativeTimes.canonicalHit_finite F x hF hx b hb] with w hw
  exact (ENNReal.ofReal_toReal hw).symm

end ItoPort.CIRCanonicalHittingMean
