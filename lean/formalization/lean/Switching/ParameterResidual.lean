import Switching.GeneratorIdentity
import Switching.OccupationPremium
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Order.Lattice

/-!
# The parameter-error terms in the C1 residual certificate

The physical generator is applied to actual first and second derivatives.
Its nominal-minus-true difference, and the premium error in the actual
affine reward, yield pointwise bounds on every pair of labels. Finite-label
spans and their probability integrals then give the manuscript's explicit
parameter term using only the supplied first moment.

No stationary density, diffusion realization, QVI regularity theorem,
optimal occupation vector, or regret comparison is assumed or asserted.
Derivative envelopes are explicit inputs, as in the C1 theorem; deriving
them from a nominal QVI remains a separate analytic task.
-/

noncomputable section
namespace Switching.ParameterResidual

open MeasureTheory Set

/-- The physical CIR differential operator, with the variance coefficient
`xiSq` supplied directly. Algebraic identities require no sign restriction. -/
def physicalGenerator (a kappa xiSq : ℝ) (u : ℝ → ℝ) (v : ℝ) : ℝ :=
  (a - kappa * v) * deriv u v + xiSq * v / 2 * deriv (deriv u) v

theorem physicalGenerator_normalized (F : ℝ) (u : ℝ → ℝ) (v : ℝ) :
    physicalGenerator 1 1 (2 / F) u v = GeneratorIdentity.generator F u v := by
  unfold physicalGenerator GeneratorIdentity.generator
  ring

/-- The sign agrees with `(nominal generator - true generator) h`. -/
def generatorError (a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : ℝ → ℝ) (v : ℝ) : ℝ :=
  physicalGenerator aHat kappaHat xiSqHat u v - physicalGenerator a kappa xiSq u v

theorem generator_error_eq (a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : ℝ → ℝ) (v : ℝ) :
    generatorError a kappa xiSq aHat kappaHat xiSqHat u v =
      (xiSqHat - xiSq) * v / 2 * deriv (deriv u) v +
        (aHat - a - (kappaHat - kappa) * v) * deriv u v := by
  unfold generatorError physicalGenerator
  ring

def generatorEnvelope (deltaA deltaKappa deltaXiSq K H0 H1 v : ℝ) : ℝ :=
  |deltaXiSq| * (H0 + H1 * v) + 2 * K * (|deltaA| + v * |deltaKappa|)

theorem generator_error_pair_eq (a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u w : ℝ → ℝ) (v : ℝ) :
    generatorError a kappa xiSq aHat kappaHat xiSqHat u v -
      generatorError a kappa xiSq aHat kappaHat xiSqHat w v =
        (xiSqHat - xiSq) / 2 * (v * (deriv (deriv u) v - deriv (deriv w) v)) +
          (aHat - a - (kappaHat - kappa) * v) * (deriv u v - deriv w v) := by
  rw [generator_error_eq, generator_error_eq]
  ring

/-- The factor two from the pair of second derivatives cancels the
one-half diffusion coefficient. No sign assumption on `H0` or `H1` is needed. -/
theorem generator_error_pair_abs_le
    (a kappa xiSq aHat kappaHat xiSqHat : ℝ) (u w : ℝ → ℝ)
    {v K H0 H1 : ℝ} (hv : 0 ≤ v)
    (hu : |deriv u v| ≤ K) (hw : |deriv w v| ≤ K)
    (huu : v * |deriv (deriv u) v| ≤ H0 + H1 * v)
    (hww : v * |deriv (deriv w) v| ≤ H0 + H1 * v) :
    |generatorError a kappa xiSq aHat kappaHat xiSqHat u v -
      generatorError a kappa xiSq aHat kappaHat xiSqHat w v| ≤
        generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 v := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hu
  have hd : |deriv u v - deriv w v| ≤ 2 * K := by
    have ht := abs_sub_le (deriv u v) 0 (deriv w v)
    simp only [sub_zero, zero_sub, abs_neg] at ht
    linarith
  have hdd : |v * (deriv (deriv u) v - deriv (deriv w) v)| ≤ 2 * (H0 + H1 * v) := by
    rw [abs_mul, abs_of_nonneg hv]
    calc
      v * |deriv (deriv u) v - deriv (deriv w) v| ≤
          v * (|deriv (deriv u) v| + |deriv (deriv w) v|) :=
        mul_le_mul_of_nonneg_left
          (by simpa using abs_sub_le (deriv (deriv u) v) 0 (deriv (deriv w) v)) hv
      _ ≤ 2 * (H0 + H1 * v) := by nlinarith
  have hb : |aHat - a - (kappaHat - kappa) * v| ≤
      |aHat - a| + v * |kappaHat - kappa| := by
    simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hv, mul_comm] using
      (abs_sub_le (aHat - a) 0 ((kappaHat - kappa) * v))
  rw [generator_error_pair_eq]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_div, abs_of_nonneg hv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hfirst := mul_le_mul_of_nonneg_left hdd (show 0 ≤ |xiSqHat - xiSq| / 2 by positivity)
  simp only [abs_mul, abs_of_nonneg hv] at hfirst
  have hsecond := mul_le_mul hb hd (abs_nonneg _) (by positivity : 0 ≤ |aHat - a| + v * |kappaHat - kappa|)
  unfold generatorEnvelope
  nlinarith

theorem generator_error_pair_le
    (a kappa xiSq aHat kappaHat xiSqHat : ℝ) (u w : ℝ → ℝ)
    {v K H0 H1 : ℝ} (hv : 0 ≤ v)
    (hu : |deriv u v| ≤ K) (hw : |deriv w v| ≤ K)
    (huu : v * |deriv (deriv u) v| ≤ H0 + H1 * v)
    (hww : v * |deriv (deriv w) v| ≤ H0 + H1 * v) :
    generatorError a kappa xiSq aHat kappaHat xiSqHat u v -
      generatorError a kappa xiSq aHat kappaHat xiSqHat w v ≤
        generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 v :=
  (le_abs_self _).trans
    (generator_error_pair_abs_le a kappa xiSq aHat kappaHat xiSqHat u w hv hu hw huu hww)

theorem physicalGenerator_measurable (a kappa xiSq : ℝ) (u : ℝ → ℝ) :
    Measurable (physicalGenerator a kappa xiSq u) := by
  unfold physicalGenerator
  fun_prop

theorem generatorError_measurable (a kappa xiSq aHat kappaHat xiSqHat : ℝ)
    (u : ℝ → ℝ) : Measurable (generatorError a kappa xiSq aHat kappaHat xiSqHat u) :=
  (physicalGenerator_measurable aHat kappaHat xiSqHat u).sub
    (physicalGenerator_measurable a kappa xiSq u)

section Labels

variable {Label : Type*}

def rewardError (leverage fee : Label → ℝ) (b bHat v : ℝ) (i : Label) : ℝ :=
  OccupationPremium.reward leverage fee id bHat i v -
    OccupationPremium.reward leverage fee id b i v

theorem reward_error_eq (leverage fee : Label → ℝ) (b bHat v : ℝ) (i : Label) :
    rewardError leverage fee b bHat v i = leverage i * (bHat - b) := by
  unfold rewardError OccupationPremium.reward
  ring

theorem reward_error_pair_abs_eq (leverage fee : Label → ℝ) (b bHat v : ℝ) (i j : Label) :
    |rewardError leverage fee b bHat v i - rewardError leverage fee b bHat v j| =
      |leverage i - leverage j| * |bHat - b| := by
  rw [reward_error_eq, reward_error_eq, ← sub_mul, abs_mul]

theorem reward_error_pair_abs_le (leverage fee : Label → ℝ) (b bHat v : ℝ)
    (i j : Label) {omega : ℝ} (hdiam : |leverage i - leverage j| ≤ omega) :
    |rewardError leverage fee b bHat v i - rewardError leverage fee b bHat v j| ≤
      omega * |bHat - b| := by
  rw [reward_error_pair_abs_eq]
  exact mul_le_mul_of_nonneg_right hdiam (abs_nonneg _)

variable [Fintype Label] [Nonempty Label]

/-- The maximum pair difference; `span_eq_max_sub_min` identifies it with
the usual maximum minus minimum over the nonempty finite label set. -/
def span (f : Label → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Label × Label => f p.1 - f p.2)

theorem pair_le_span (f : Label → ℝ) (i j : Label) : f i - f j ≤ span f :=
  Finset.le_sup' (fun p : Label × Label => f p.1 - f p.2) (Finset.mem_univ (i, j))

theorem abs_pair_le_span (f : Label → ℝ) (i j : Label) : |f i - f j| ≤ span f := by
  exact abs_le.mpr ⟨by linarith [pair_le_span f j i], pair_le_span f i j⟩

theorem span_nonneg (f : Label → ℝ) : 0 ≤ span f := by
  obtain ⟨i⟩ := ‹Nonempty Label›
  simpa only [sub_self] using pair_le_span f i i

theorem span_le_of_pair_le (f : Label → ℝ) {B : ℝ}
    (h : ∀ i j, f i - f j ≤ B) : span f ≤ B :=
  Finset.sup'_le _ _ (fun p _ => h p.1 p.2)

theorem span_le_of_pair_abs_le (f : Label → ℝ) {B : ℝ}
    (h : ∀ i j, |f i - f j| ≤ B) : span f ≤ B :=
  span_le_of_pair_le f fun i j => (le_abs_self _).trans (h i j)

theorem span_eq_max_sub_min (f : Label → ℝ) :
    span f = Finset.univ.sup' Finset.univ_nonempty f -
      Finset.univ.inf' Finset.univ_nonempty f := by
  apply le_antisymm
  · apply span_le_of_pair_le
    intro i j
    exact sub_le_sub (Finset.le_sup' f (Finset.mem_univ i))
      (Finset.inf'_le f (Finset.mem_univ j))
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hi, hj]
    exact pair_le_span f i j

theorem span_add_le (f g : Label → ℝ) :
    span (fun i => f i + g i) ≤ span f + span g := by
  apply span_le_of_pair_le
  intro i j
  linarith [pair_le_span f i j, pair_le_span g i j]

theorem span_measurable (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun v => span (fun i => f i v)) := by
  have h := Finset.measurable_sup' (Finset.univ_nonempty : (Finset.univ : Finset (Label × Label)).Nonempty)
    (f := fun p : Label × Label => fun v => f p.1 v - f p.2 v)
    (fun p _ => (hf p.1).sub (hf p.2))
  convert h using 1
  ext v
  simp only [span, Finset.sup'_apply]

theorem reward_error_span_le (leverage fee : Label → ℝ) (b bHat v : ℝ) :
    span (rewardError leverage fee b bHat v) ≤ span leverage * |bHat - b| :=
  span_le_of_pair_abs_le _ fun i j =>
    reward_error_pair_abs_le leverage fee b bHat v i j (abs_pair_le_span leverage i j)

theorem generator_error_span_le
    (a kappa xiSq aHat kappaHat xiSqHat : ℝ) (u : Label → ℝ → ℝ)
    {v K H0 H1 : ℝ} (hv : 0 ≤ v)
    (hu : ∀ i, |deriv (u i) v| ≤ K)
    (huu : ∀ i, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    span (fun i => generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v) ≤
      generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 v :=
  span_le_of_pair_abs_le _ fun i j =>
    generator_error_pair_abs_le a kappa xiSq aHat kappaHat xiSqHat (u i) (u j)
      hv (hu i) (hu j) (huu i) (huu j)

theorem parameter_error_span_le (leverage fee : Label → ℝ) (b bHat : ℝ)
    (a kappa xiSq aHat kappaHat xiSqHat : ℝ) (u : Label → ℝ → ℝ)
    {v K H0 H1 : ℝ} (hv : 0 ≤ v)
    (hu : ∀ i, |deriv (u i) v| ≤ K)
    (huu : ∀ i, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    span (fun i => rewardError leverage fee b bHat v i +
      generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v) ≤
        span leverage * |bHat - b| +
          generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 v :=
  (span_add_le _ _).trans (add_le_add (reward_error_span_le leverage fee b bHat v)
    (generator_error_span_le a kappa xiSq aHat kappaHat xiSqHat u hv hu huu))

end Labels

theorem generatorEnvelope_eq_affine (deltaA deltaKappa deltaXiSq K H0 H1 v : ℝ) :
    generatorEnvelope deltaA deltaKappa deltaXiSq K H0 H1 v =
      (|deltaXiSq| * H0 + 2 * K * |deltaA|) +
        (|deltaXiSq| * H1 + 2 * K * |deltaKappa|) * v := by
  unfold generatorEnvelope
  ring

theorem generatorEnvelope_integrable (deltaA deltaKappa deltaXiSq K H0 H1 : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hmean : Integrable (fun v : ℝ => v) μ) :
    Integrable (generatorEnvelope deltaA deltaKappa deltaXiSq K H0 H1) μ := by
  change Integrable (fun v => generatorEnvelope deltaA deltaKappa deltaXiSq K H0 H1 v) μ
  simp_rw [generatorEnvelope_eq_affine]
  exact (integrable_const _).add (hmean.const_mul _)

/-- The probability normalization and the first moment are the only measure
facts needed to evaluate the explicit parameter envelope. -/
theorem integral_generatorEnvelope (deltaA deltaKappa deltaXiSq K H0 H1 : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {theta : ℝ}
    (hid : Integrable (fun v : ℝ => v) μ) (hmean : (∫ v, v ∂μ) = theta) :
    (∫ v, generatorEnvelope deltaA deltaKappa deltaXiSq K H0 H1 v ∂μ) =
      generatorEnvelope deltaA deltaKappa deltaXiSq K H0 H1 theta := by
  simp_rw [generatorEnvelope_eq_affine]
  rw [integral_add (integrable_const _) (hid.const_mul _), integral_const_mul, hmean]
  simp

section IntegralBounds

variable {Label : Type*} [Fintype Label] [Nonempty Label]

/-- All measurability is proved from the actual derivatives. The derivative
envelopes may hold only almost everywhere and require no density assumption. -/
theorem generator_error_span_integrable
    (a kappa xiSq aHat kappaHat xiSqHat : ℝ) (u : Label → ℝ → ℝ)
    {K H0 H1 : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ i, ∀ᵐ v ∂μ, |deriv (u i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂μ, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    Integrable (fun v => span (fun i =>
      generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v)) μ := by
  apply (generatorEnvelope_integrable (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq)
    K H0 H1 hid).mono'
    (span_measurable _ (fun i => generatorError_measurable a kappa xiSq aHat kappaHat xiSqHat (u i))).aestronglyMeasurable
  filter_upwards [hpos, ae_all_iff.mpr hu, ae_all_iff.mpr huu] with v hv hdu hddu
  rw [Real.norm_eq_abs, abs_of_nonneg (span_nonneg _)]
  exact generator_error_span_le a kappa xiSq aHat kappaHat xiSqHat u hv hdu hddu

/-- The generator span integrates to at most the manuscript's `Gamma` term
under any probability measure with the stated mean, not only a Gamma law. -/
theorem integral_generator_error_span_le
    (a kappa xiSq aHat kappaHat xiSqHat : ℝ) (u : Label → ℝ → ℝ)
    {K H0 H1 theta : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hmean : (∫ v, v ∂μ) = theta)
    (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ i, ∀ᵐ v ∂μ, |deriv (u i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂μ, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    (∫ v, span (fun i => generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v) ∂μ) ≤
      generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 theta := by
  rw [← integral_generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq)
    K H0 H1 hid hmean]
  apply integral_mono_ae
    (generator_error_span_integrable a kappa xiSq aHat kappaHat xiSqHat u hid hpos hu huu)
    (generatorEnvelope_integrable _ _ _ _ _ _ hid)
  filter_upwards [hpos, ae_all_iff.mpr hu, ae_all_iff.mpr huu] with v hv hdu hddu
  exact generator_error_span_le a kappa xiSq aHat kappaHat xiSqHat u hv hdu hddu

theorem reward_error_span_integrable (leverage fee : Label → ℝ) (b bHat : ℝ)
    {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (fun v => span (rewardError leverage fee b bHat v)) μ := by
  simp_rw [show ∀ v, rewardError leverage fee b bHat v = fun i => leverage i * (bHat - b)
    from fun v => funext (reward_error_eq leverage fee b bHat v)]
  exact integrable_const _

theorem integral_reward_error_span_le (leverage fee : Label → ℝ) (b bHat : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    (∫ v, span (rewardError leverage fee b bHat v) ∂μ) ≤ span leverage * |bHat - b| := by
  apply (integral_mono_ae (reward_error_span_integrable leverage fee b bHat)
    (integrable_const _) (ae_of_all μ (reward_error_span_le leverage fee b bHat))).trans
  simp

/-- The integral of the two actual parameter-error spans is bounded by
`omega * |bHat-b| + Gamma(theta)`, with `omega` the actual leverage span. -/
theorem integral_parameter_spans_le (leverage fee : Label → ℝ) (b bHat : ℝ)
    (a kappa xiSq aHat kappaHat xiSqHat : ℝ) (u : Label → ℝ → ℝ)
    {K H0 H1 theta : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hid : Integrable (fun v : ℝ => v) μ) (hmean : (∫ v, v ∂μ) = theta)
    (hpos : ∀ᵐ v ∂μ, 0 ≤ v)
    (hu : ∀ i, ∀ᵐ v ∂μ, |deriv (u i) v| ≤ K)
    (huu : ∀ i, ∀ᵐ v ∂μ, v * |deriv (deriv (u i)) v| ≤ H0 + H1 * v) :
    (∫ v, (span (rewardError leverage fee b bHat v) +
      span (fun i => generatorError a kappa xiSq aHat kappaHat xiSqHat (u i) v)) ∂μ) ≤
        span leverage * |bHat - b| +
          generatorEnvelope (aHat - a) (kappaHat - kappa) (xiSqHat - xiSq) K H0 H1 theta := by
  rw [integral_add (reward_error_span_integrable leverage fee b bHat)
    (generator_error_span_integrable a kappa xiSq aHat kappaHat xiSqHat u hid hpos hu huu)]
  exact add_le_add (integral_reward_error_span_le leverage fee b bHat)
    (integral_generator_error_span_le a kappa xiSq aHat kappaHat xiSqHat u hid hmean hpos hu huu)

end IntegralBounds

end Switching.ParameterResidual
end
