import Switching.ResidualComparison
import Switching.ParameterResidual
import Switching.HoldingMask

/-!
# Nominal residuals and parameter spans for holding masks

The true residual is exactly the nominal residual plus the actual reward
and generator errors. A finite maximum over the candidate's holding mask,
minus the full-label minimum, changes by at most the two full-label spans.
Both fixed and measurable state-dependent masks are treated. Their
integrals give the explicit parameter term in supplement C1.

The final value comparison concerns the original compact-balanced measure
class and compact C2 certificates for a normalized true generator. It does
not extend the comparison to arbitrary C1,1 certificates or identify the
measure objective with a stochastic CIR gain.
-/

noncomputable section
namespace Switching.ResidualPerturbation

open MeasureTheory Set Filter ParameterResidual

variable {Label : Type*}

/-- The residual uses the physical operator on the actual derivatives. -/
def physicalResidual (leverage fee : Label → ℝ) (premium g a kappa xiSq : ℝ)
    (u : Label → ℝ → ℝ) (i : Label) (v : ℝ) : ℝ :=
  g - OccupationPremium.reward leverage fee id premium i v -
    physicalGenerator a kappa xiSq (u i) v

theorem residual_perturbation_eq (leverage fee : Label → ℝ)
    (b bHat g a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : Label → ℝ → ℝ) (i : Label) (v : ℝ) :
    physicalResidual leverage fee b g a kappa xiSq u i v =
      physicalResidual leverage fee bHat g aHat kappaHat xiSqHat u i v +
        rewardError leverage fee b bHat v i +
          generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v := by
  unfold physicalResidual rewardError generatorError
  ring

section FiniteLabels

variable [Fintype Label] [Nonempty Label]

/-- A fixed nonempty holding mask and the complete label set. -/
def maskedSpan (S : Finset Label) (hS : S.Nonempty) (f : Label → ℝ) : ℝ :=
  S.sup' hS f - Finset.univ.inf' Finset.univ_nonempty f

theorem pair_le_maskedSpan (S : Finset Label) (hS : S.Nonempty)
    (f : Label → ℝ) {i : Label} (hi : i ∈ S) (j : Label) :
    f i - f j ≤ maskedSpan S hS f :=
  sub_le_sub (Finset.le_sup' f hi) (Finset.inf'_le f (Finset.mem_univ j))

theorem maskedSpan_add_le (S : Finset Label) (hS : S.Nonempty) (f r : Label → ℝ) :
    maskedSpan S hS (fun i => f i + r i) ≤ maskedSpan S hS f + span r := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun i => f i + r i)
  obtain ⟨j, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => f i + r i)
  unfold maskedSpan
  rw [hmax, hmin]
  have hpair := pair_le_maskedSpan S hS f hi j
  have herror := pair_le_span r i j
  unfold maskedSpan at hpair
  linarith

theorem maskedSpan_two_errors_le (S : Finset Label) (hS : S.Nonempty)
    (f r t : Label → ℝ) :
    maskedSpan S hS (fun i => f i + r i + t i) ≤
      maskedSpan S hS f + (span r + span t) := by
  have hfirst := maskedSpan_add_le S hS f r
  have hsecond := maskedSpan_add_le S hS (fun i => f i + r i) t
  linarith

theorem masked_residual_le (S : Finset Label) (hS : S.Nonempty)
    (leverage fee : Label → ℝ) (b bHat g a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : Label → ℝ → ℝ) (v : ℝ) :
    maskedSpan S hS (fun i => physicalResidual leverage fee b g a kappa xiSq u i v) ≤
      maskedSpan S hS (fun i => physicalResidual leverage fee bHat g aHat kappaHat xiSqHat u i v) +
        (span (rewardError leverage fee b bHat v) +
          span (fun i => generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v)) := by
  have heq : (fun i => physicalResidual leverage fee b g a kappa xiSq u i v) =
      fun i => physicalResidual leverage fee bHat g aHat kappaHat xiSqHat u i v +
        rewardError leverage fee b bHat v i +
          generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v :=
    funext fun i => residual_perturbation_eq leverage fee b bHat g a kappa xiSq
      aHat kappaHat xiSqHat u i v
  rw [heq]
  exact maskedSpan_two_errors_le S hS _ _ _

theorem maskedSpan_integrable (S : Finset Label) (hS : S.Nonempty)
    (f : Label → ℝ → ℝ) {μ : Measure ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun v => maskedSpan S hS (fun i => f i v)) μ := by
  have hsup := ResidualComparison.integrable_sup' μ S hS f (fun i _ => hf i)
  have hinf := ResidualComparison.integrable_inf' μ Finset.univ Finset.univ_nonempty f
    (fun i _ => hf i)
  convert hsup.sub hinf using 1
  ext v
  simp only [maskedSpan, Finset.sup'_apply, Finset.inf'_apply, Pi.sub_apply]

end FiniteLabels

/-- First-moment integrability and the stated derivative envelopes imply
integrability of the actual physical generator; no density is required. -/
theorem physicalGenerator_integrable_of_bounds (a kappa xiSq : ℝ) (u : ℝ → ℝ)
    {K H0 H1 : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ᵐ v ∂μ, |deriv u v| ≤ K)
    (huu : ∀ᵐ v ∂μ, v * |deriv (deriv u) v| ≤ H0 + H1 * v) :
    Integrable (physicalGenerator a kappa xiSq u) μ := by
  apply (generatorEnvelope_integrable a kappa xiSq K H0 H1 hid).mono'
    (physicalGenerator_measurable a kappa xiSq u).aestronglyMeasurable
  filter_upwards [hpos, hu, huu] with v hv hd hdd
  have hK : 0 ≤ K := (abs_nonneg _).trans hd
  have hH : 0 ≤ H0 + H1 * v := (mul_nonneg hv (abs_nonneg _)).trans hdd
  have hz : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun x => deriv_const x 0
  have h := generator_error_pair_abs_le 0 0 0 a kappa xiSq u (fun _ => 0) hv hd
    (by simpa only [hz, abs_zero] using hK) hdd
    (by simpa only [hz, abs_zero, mul_zero] using hH)
  simpa only [Real.norm_eq_abs, generatorError, physicalGenerator, hz,
    zero_mul, sub_zero, mul_zero, zero_div, zero_add, sub_self, add_zero] using h

theorem physicalResidual_integrable (leverage fee : Label → ℝ)
    (premium g a kappa xiSq : ℝ) (u : Label → ℝ → ℝ) (i : Label)
    {K H0 H1 : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ᵐ v ∂μ, |deriv (u i) v| ≤ K)
    (huu : ∀ᵐ v ∂μ, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    Integrable (physicalResidual leverage fee premium g a kappa xiSq u i) μ := by
  have hreward : Integrable (OccupationPremium.reward leverage fee id premium i) μ := by
    unfold OccupationPremium.reward
    exact (integrable_const _).sub (hid.const_mul _)
  exact ((integrable_const g).sub hreward).sub
    (physicalGenerator_integrable_of_bounds a kappa xiSq (u i) hid hpos hu huu)

section IntegralComparison

variable [Fintype Label] [Nonempty Label]

/-- The comparison of actual residual integrals holds for a general finite
measure. Its total mass has not yet been normalized to one. -/
theorem integral_masked_residual_le_spans (S : Finset Label) (hS : S.Nonempty)
    (leverage fee : Label → ℝ) (b bHat g a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : Label → ℝ → ℝ) {K H0 H1 : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ i, ∀ᵐ v ∂μ, |deriv (u i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂μ, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    (∫ v, maskedSpan S hS (fun i => physicalResidual leverage fee b g a kappa xiSq u i v) ∂μ) ≤
      (∫ v, maskedSpan S hS (fun i => physicalResidual leverage fee bHat g aHat kappaHat xiSqHat u i v) ∂μ) +
        ∫ v, (span (rewardError leverage fee b bHat v) +
          span (fun i => generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v)) ∂μ := by
  have ht := maskedSpan_integrable S hS _
    (fun i => physicalResidual_integrable leverage fee b g a kappa xiSq u i hid hpos (hu i) (huu i))
  have hn := maskedSpan_integrable S hS _
    (fun i => physicalResidual_integrable leverage fee bHat g aHat kappaHat xiSqHat u i hid hpos (hu i) (huu i))
  have he := (reward_error_span_integrable leverage fee b bHat (μ := μ)).add
    (generator_error_span_integrable a kappa xiSq aHat kappaHat xiSqHat u hid hpos hu huu)
  have hadd := integral_add hn he
  simp only [Pi.add_apply] at hadd
  rw [← hadd]
  exact integral_mono_ae ht (hn.add he) (ae_of_all μ
    (masked_residual_le S hS leverage fee b bHat g a kappa xiSq aHat kappaHat xiSqHat u))

/-- Probability normalization and the supplied mean turn the two error
spans into the explicit C1 parameter constants. -/
theorem integral_masked_residual_le (S : Finset Label) (hS : S.Nonempty)
    (leverage fee : Label → ℝ) (b bHat g a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : Label → ℝ → ℝ) {K H0 H1 theta : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hmean : (∫ v, v ∂μ) = theta)
    (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ i, ∀ᵐ v ∂μ, |deriv (u i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂μ, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    (∫ v, maskedSpan S hS (fun i => physicalResidual leverage fee b g a kappa xiSq u i v) ∂μ) ≤
      (∫ v, maskedSpan S hS (fun i => physicalResidual leverage fee bHat g aHat kappaHat xiSqHat u i v) ∂μ) +
        (span leverage * |bHat - b| +
          generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 theta) :=
  (integral_masked_residual_le_spans S hS leverage fee b bHat g a kappa xiSq aHat kappaHat xiSqHat
    u hid hpos hu huu).trans
    (add_le_add le_rfl (integral_parameter_spans_le leverage fee b bHat a kappa xiSq
      aHat kappaHat xiSqHat u hid hmean hpos hu huu))

end IntegralComparison

section DynamicMasks

variable [Fintype Label] [DecidableEq Label] [Nonempty Label]

/-- The manuscript's state-dependent maximum over retained holding labels,
minus the actual full-label residual minimum. -/
def dynamicMaskedSpan (mask : ℝ → Finset Label) (f : Label → ℝ → ℝ) (v : ℝ) : ℝ :=
  HoldingMask.maximum mask f v - (Finset.univ.inf' Finset.univ_nonempty f) v

omit [DecidableEq Label] in
theorem dynamicMaskedSpan_eq (mask : ℝ → Finset Label) (hne : ∀ v, (mask v).Nonempty)
    (f : Label → ℝ → ℝ) (v : ℝ) :
    dynamicMaskedSpan mask f v = maskedSpan (mask v) (hne v) (fun i => f i v) := by
  simp only [dynamicMaskedSpan, HoldingMask.maximum_eq mask f v (hne v),
    maskedSpan, Finset.inf'_apply]

theorem dynamicMaskedSpan_integrable (mask : ℝ → Finset Label)
    (hmeas : ∀ i, MeasurableSet {v | i ∈ mask v})
    (f : Label → ℝ → ℝ) {μ : Measure ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (dynamicMaskedSpan mask f) μ :=
  (HoldingMask.maximum_integrable μ mask f (HoldingMask.fibers_measurable mask hmeas) hf).sub
    (ResidualComparison.integrable_inf' μ Finset.univ Finset.univ_nonempty f (fun i _ => hf i))

/-- The state-dependent mask version needs only measurable label membership;
all residual and maximum integrability follows from the derivative bounds. -/
theorem integral_dynamic_masked_residual_le
    (mask : ℝ → Finset Label) (hne : ∀ v, (mask v).Nonempty)
    (hmeas : ∀ i, MeasurableSet {v | i ∈ mask v})
    (leverage fee : Label → ℝ) (b bHat g a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : Label → ℝ → ℝ) {K H0 H1 theta : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hmean : (∫ v, v ∂μ) = theta)
    (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ i, ∀ᵐ v ∂μ, |deriv (u i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂μ, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    (∫ v, dynamicMaskedSpan mask (physicalResidual leverage fee b g a kappa xiSq u) v ∂μ) ≤
      (∫ v, dynamicMaskedSpan mask (physicalResidual leverage fee bHat g aHat kappaHat xiSqHat u) v ∂μ) +
        (span leverage * |bHat - b| +
          generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 theta) := by
  have ht := dynamicMaskedSpan_integrable mask hmeas _
    (fun i => physicalResidual_integrable leverage fee b g a kappa xiSq u i hid hpos (hu i) (huu i))
  have hn := dynamicMaskedSpan_integrable mask hmeas _
    (fun i => physicalResidual_integrable leverage fee bHat g aHat kappaHat xiSqHat u i hid hpos (hu i) (huu i))
  have he := (reward_error_span_integrable leverage fee b bHat (μ := μ)).add
    (generator_error_span_integrable a kappa xiSq aHat kappaHat xiSqHat u hid hpos hu huu)
  have hpoint : ∀ v,
      dynamicMaskedSpan mask (physicalResidual leverage fee b g a kappa xiSq u) v ≤
        dynamicMaskedSpan mask (physicalResidual leverage fee bHat g aHat kappaHat xiSqHat u) v +
          (span (rewardError leverage fee b bHat v) +
            span (fun i => generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v)) := by
    intro v
    rw [dynamicMaskedSpan_eq mask hne, dynamicMaskedSpan_eq mask hne]
    exact masked_residual_le (mask v) (hne v) leverage fee b bHat g
      a kappa xiSq aHat kappaHat xiSqHat u v
  have hcompare := integral_mono_ae ht (hn.add he) (ae_of_all μ hpoint)
  have hadd := integral_add hn he
  simp only [Pi.add_apply] at hadd hcompare
  rw [hadd] at hcompare
  have hparam := integral_parameter_spans_le leverage fee b bHat a kappa xiSq
    aHat kappaHat xiSqHat u hid hmean hpos hu huu
  linarith

end DynamicMasks

section CompactComparison

variable {F : ℝ} {N : ℕ}

theorem compactResidual_eq_physical (leverage fee : Fin (N + 1) → ℝ)
    (premium g F : ℝ) (φ : Fin (N + 1) → CompactBalance.TestFunction) :
    ResidualComparison.compactResidual leverage fee premium g F φ =
      physicalResidual leverage fee premium g 1 1 (2 / F) (fun i => (φ i).toFun) := by
  funext i v
  unfold ResidualComparison.compactResidual OccupationGap.runningResidual physicalResidual
  rw [physicalGenerator_normalized]

private theorem law_state_nonneg (F : ℝ) : ∀ᵐ v ∂GammaMeasure.law F, 0 ≤ v := by
  have hstrict : ∀ᵐ v ∂GammaMeasure.law F, 0 < v := by
    rw [ae_iff]
    simpa only [not_lt, ← mem_Iic, ofPred_mem_eq] using GammaMeasure.law_nonpositive F
  exact hstrict.mono fun _ hv => hv.le

/-- A fixed-mask C1 parameter bound for an actual candidate in the original
measure class. The true model is normalized; the nominal physical
coefficients and nominal premium are arbitrary real numbers. -/
theorem compact_value_sub_gain_le_parameter_error (hF : 1 < F)
    (q : BalancedPremium.Policy F N) (leverage fee : Fin (N + 1) → ℝ)
    (cost b bHat g aHat kappaHat xiSqHat : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction)
    (S : Finset (Fin (N + 1))) (hS : S.Nonempty)
    (hsupport : ∀ i, i ∉ S → BalancedPremium.occupation q i = 0)
    (hstrip : ∀ e : OccupationGap.Edge (Fin (N + 1)), ∀ v, 0 < v →
      (φ e.val.2) v - (φ e.val.1) v ≤ cost)
    {K H0 H1 : ℝ}
    (hu : ∀ i, ∀ᵐ v ∂GammaMeasure.law F, |deriv (φ i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂GammaMeasure.law F,
      v * |deriv (deriv (φ i)) v| ≤ H0 + H1 * v) :
    0 ≤ BalancedPremium.value F N leverage fee cost b -
      BalancedPremium.gain leverage fee cost q b ∧
    BalancedPremium.value F N leverage fee cost b -
      BalancedPremium.gain leverage fee cost q b ≤
      (∫ v, maskedSpan S hS (fun i =>
        physicalResidual leverage fee bHat g aHat kappaHat xiSqHat (fun j => (φ j).toFun) i v)
          ∂GammaMeasure.law F) +
      OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost +
      span leverage * |bHat - b| +
      generatorEnvelope (aHat - 1) (kappaHat - 1) (xiSqHat - 2 / F) K H0 H1 1 := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hbase := ResidualComparison.compact_value_sub_gain_le_finite_mask
    hF q leverage fee cost b g φ S hS hsupport hstrip
  dsimp only at hbase
  rw [compactResidual_eq_physical] at hbase
  have hbound := integral_masked_residual_le S hS leverage fee b bHat g 1 1 (2 / F)
    aHat kappaHat xiSqHat (fun i => (φ i).toFun)
    (GammaMeasure.integrable_id_law hF) (GammaMeasure.integral_id_law hF)
    (law_state_nonneg F) hu huu
  have hbase' : BalancedPremium.value F N leverage fee cost b -
      BalancedPremium.gain leverage fee cost q b ≤
      (∫ v, maskedSpan S hS (fun i =>
        physicalResidual leverage fee b g 1 1 (2 / F) (fun j => (φ j).toFun) i v)
          ∂GammaMeasure.law F) +
        OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost := by
    simpa only [maskedSpan, Finset.sup'_apply, Finset.inf'_apply] using hbase.2
  exact ⟨hbase.1, by linarith⟩

/-- The original state-dependent C1 holding mask is supported only almost
everywhere under the candidate occupation. The conclusion concerns the
actual normalized balanced-measure supremum, without an optimizer premise. -/
theorem compact_value_sub_gain_le_dynamic_parameter_error (hF : 1 < F)
    (q : BalancedPremium.Policy F N) (leverage fee : Fin (N + 1) → ℝ)
    (cost b bHat g aHat kappaHat xiSqHat : ℝ)
    (φ : Fin (N + 1) → CompactBalance.TestFunction)
    (mask : ℝ → Finset (Fin (N + 1))) (hne : ∀ v, (mask v).Nonempty)
    (hmeas : ∀ i, MeasurableSet {v | i ∈ mask v})
    (hsupport : ∀ i, ∀ᵐ v ∂BalancedPremium.occupation q i, i ∈ mask v)
    (hstrip : ∀ e : OccupationGap.Edge (Fin (N + 1)), ∀ v, 0 < v →
      (φ e.val.2) v - (φ e.val.1) v ≤ cost)
    {K H0 H1 : ℝ}
    (hu : ∀ i, ∀ᵐ v ∂GammaMeasure.law F, |deriv (φ i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂GammaMeasure.law F,
      v * |deriv (deriv (φ i)) v| ≤ H0 + H1 * v) :
    0 ≤ BalancedPremium.value F N leverage fee cost b -
      BalancedPremium.gain leverage fee cost q b ∧
    BalancedPremium.value F N leverage fee cost b -
      BalancedPremium.gain leverage fee cost q b ≤
      (∫ v, dynamicMaskedSpan mask
        (physicalResidual leverage fee bHat g aHat kappaHat xiSqHat (fun j => (φ j).toFun)) v
          ∂GammaMeasure.law F) +
      OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost +
      span leverage * |bHat - b| +
      generatorEnvelope (aHat - 1) (kappaHat - 1) (xiSqHat - 2 / F) K H0 H1 1 := by
  have : IsProbabilityMeasure (GammaMeasure.law F) := GammaMeasure.law_isProbabilityMeasure hF
  have hbase := HoldingMask.compact_value_sub_gain_le
    hF q leverage fee cost b g φ mask hne hmeas hsupport hstrip
  dsimp only at hbase
  rw [compactResidual_eq_physical] at hbase
  have hbound := integral_dynamic_masked_residual_le mask hne hmeas leverage fee b bHat g
    1 1 (2 / F) aHat kappaHat xiSqHat (fun i => (φ i).toFun)
    (GammaMeasure.integrable_id_law hF) (GammaMeasure.integral_id_law hF)
    (law_state_nonneg F) hu huu
  have hbase' : BalancedPremium.value F N leverage fee cost b -
      BalancedPremium.gain leverage fee cost q b ≤
      (∫ v, dynamicMaskedSpan mask
        (physicalResidual leverage fee b g 1 1 (2 / F) (fun j => (φ j).toFun)) v
          ∂GammaMeasure.law F) +
        OccupationGap.switchingGap (BalancedPremium.switching q) (fun i => (φ i).toFun) cost :=
    hbase.2
  exact ⟨hbase.1, by linarith⟩

end CompactComparison

end Switching.ResidualPerturbation
end
