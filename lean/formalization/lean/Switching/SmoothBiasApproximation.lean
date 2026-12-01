import Switching.SmoothPositivePart
import Switching.BiasRegularity

/-!
# Smooth approximation of the actual integral biases

The positive part in the integral defining the bias is replaced by the
explicit smooth approximant from `SmoothPositivePart`. The resulting values
are `C²` on the positive state space. Values and first derivatives converge
with explicit errors; second derivatives eventually agree away from the
zero of the edge and are uniformly bounded on every positive compact interval.

These are deterministic analytic approximations. They do not assert an Itô
formula, stochastic admissibility, or a stationary-process identification.
-/

noncomputable section
namespace Switching.SmoothBiasApproximation
open MeasureTheory Set Filter
open scoped Topology

/-- The actual shifted integral value with its clipping smoothly approximated. -/
def value (M : ℕ) (F eta a b c x : ℝ) : ℝ :=
  -(a ^ 2 / 2) * x -
    (∫ y in 0..x, SmoothPositivePart.approx M (BiasOscillation.edge F eta a b y)) + c

private theorem integrand_continuous {F : ℝ} (hF : 1 < F) (M : ℕ) (eta a b : ℝ) :
    Continuous (fun x => SmoothPositivePart.approx M (BiasOscillation.edge F eta a b x)) :=
  (SmoothPositivePart.approx_continuous M).comp (BiasOscillation.edge_continuous hF eta a b)

/-- Differentiation is valid at every real state, including the original clipping point. -/
theorem value_hasDerivAt {F : ℝ} (hF : 1 < F) (M : ℕ) (eta a b c x : ℝ) :
    HasDerivAt (value M F eta a b c)
      (-(a ^ 2 / 2) - SmoothPositivePart.approx M (BiasOscillation.edge F eta a b x)) x := by
  have hc := integrand_continuous hF M eta a b
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert (((hasDerivAt_id x).const_mul (-(a ^ 2 / 2))).sub hi).add_const c using 1
  · rfl
  · simp

theorem value_deriv {F : ℝ} (hF : 1 < F) (M : ℕ) (eta a b c : ℝ) :
    deriv (value M F eta a b c) = fun x =>
      -(a ^ 2 / 2) - SmoothPositivePart.approx M (BiasOscillation.edge F eta a b x) :=
  funext (fun x => (value_hasDerivAt hF M eta a b c x).deriv)

theorem value_C1 {F : ℝ} (hF : 1 < F) (M : ℕ) (eta a b c : ℝ) :
    Differentiable ℝ (value M F eta a b c) ∧ Continuous (deriv (value M F eta a b c)) := by
  refine ⟨fun x => (value_hasDerivAt hF M eta a b c x).differentiableAt, ?_⟩
  rw [value_deriv hF]
  exact continuous_const.sub (integrand_continuous hF M eta a b)

/-- A global error estimate; on the state space `|x|` can be replaced by `x`. -/
theorem value_abs_sub_le {F : ℝ} (hF : 1 < F) (M : ℕ) (eta a b c x : ℝ) :
    |value M F eta a b c x - (GeneratorIdentity.value F eta a b x + c)| ≤
      2 * |x| / SmoothCutoff.scale M := by
  have hpc := BiasOscillation.positiveEdge_continuous hF eta a b
  have hsc := integrand_continuous hF M eta a b
  have heq : value M F eta a b c x - (GeneratorIdentity.value F eta a b x + c) =
      ∫ y in 0..x, BiasOscillation.positiveEdge F eta a b y -
        SmoothPositivePart.approx M (BiasOscillation.edge F eta a b y) := by
    rw [intervalIntegral.integral_sub (hpc.intervalIntegrable 0 x) (hsc.intervalIntegrable 0 x)]
    unfold value GeneratorIdentity.value BiasOscillation.bias
    ring
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := x) (C := 2 / SmoothCutoff.scale M)
    (f := fun y => BiasOscillation.positiveEdge F eta a b y -
      SmoothPositivePart.approx M (BiasOscillation.edge F eta a b y)) (fun y _ => by
        simpa only [Real.norm_eq_abs, BiasOscillation.positiveEdge, abs_sub_comm] using
          SmoothPositivePart.approx_abs_sub_le M (BiasOscillation.edge F eta a b y))
  simp only [Real.norm_eq_abs, sub_zero] at h
  convert h using 1
  ring

theorem value_abs_sub_le_of_nonneg {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x)
    (M : ℕ) (eta a b c : ℝ) :
    |value M F eta a b c x - (GeneratorIdentity.value F eta a b x + c)| ≤
      2 * x / SmoothCutoff.scale M := by
  simpa only [abs_of_nonneg hx] using value_abs_sub_le hF M eta a b c x

/-- First derivatives converge uniformly even across the clipping point. -/
theorem deriv_abs_sub_le {F : ℝ} (hF : 1 < F) (M : ℕ) (eta a b c x : ℝ) :
    |deriv (value M F eta a b c) x -
      deriv (fun y => GeneratorIdentity.value F eta a b y + c) x| ≤
      2 / SmoothCutoff.scale M := by
  rw [value_deriv hF, deriv_add_const', GeneratorIdentity.value_deriv hF]
  dsimp only
  rw [show -(a ^ 2 / 2) - SmoothPositivePart.approx M (BiasOscillation.edge F eta a b x) -
      (-(a ^ 2 / 2) - BiasOscillation.positiveEdge F eta a b x) =
      BiasOscillation.positiveEdge F eta a b x -
        SmoothPositivePart.approx M (BiasOscillation.edge F eta a b x) by ring]
  simpa only [BiasOscillation.positiveEdge, abs_sub_comm] using
    SmoothPositivePart.approx_abs_sub_le M (BiasOscillation.edge F eta a b x)

theorem second_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (M : ℕ) (eta a b c : ℝ) :
    HasDerivAt (deriv (value M F eta a b c))
      (-(deriv (SmoothPositivePart.approx M) (BiasOscillation.edge F eta a b x) *
        GeneratorIdentity.edgeSlope F eta a b x)) x := by
  rw [value_deriv hF]
  exact (((SmoothPositivePart.approx_smooth M (n := 1)).differentiable (by norm_num)
    (BiasOscillation.edge F eta a b x)).hasDerivAt.comp x
      (GeneratorIdentity.edge_hasDerivAt hF hx eta a b)).const_sub (-(a ^ 2 / 2))

theorem second_deriv {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (M : ℕ) (eta a b c : ℝ) :
    deriv (deriv (value M F eta a b c)) x =
      -(deriv (SmoothPositivePart.approx M) (BiasOscillation.edge F eta a b x) *
        GeneratorIdentity.edgeSlope F eta a b x) :=
  (second_hasDerivAt hF hx M eta a b c).deriv

theorem second_deriv_continuousOn {F : ℝ} (hF : 1 < F)
    (M : ℕ) (eta a b c : ℝ) :
    ContinuousOn (deriv (deriv (value M F eta a b c))) (Ioi 0) := by
  have hc : Continuous (deriv (SmoothPositivePart.approx M)) :=
    (SmoothPositivePart.approx_smooth M (n := 1)).continuous_deriv (by norm_num)
  apply (((hc.comp (BiasOscillation.edge_continuous hF eta a b)).continuousOn.mul
    (BiasRegularity.edgeSlope_continuousOn hF eta a b)).neg).congr
  intro x hx
  exact second_deriv hF hx M eta a b c

/-- No second derivative at the original clipping point is needed for this `C²` approximant. -/
theorem value_contDiffOn_two {F : ℝ} (hF : 1 < F) (M : ℕ) (eta a b c : ℝ) :
    ContDiffOn ℝ 2 (value M F eta a b c) (Ioi 0) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨(value_C1 hF M eta a b c).1.differentiableOn, by norm_num, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (second_hasDerivAt hF hx M eta a b c).differentiableAt.differentiableWithinAt,
    by norm_num, ?_⟩
  exact contDiffOn_zero.mpr (second_deriv_continuousOn hF M eta a b c)

/-- On each positive compact interval the second derivatives have one bound for all scales. -/
theorem exists_second_deriv_bound {F r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (eta a b c R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M x, x ∈ Icc r R →
      |deriv (deriv (value M F eta a b c)) x| ≤ K := by
  obtain ⟨D, hD, hbound⟩ := SmoothPositivePart.exists_derivative_bound
  have hc := (BiasRegularity.edgeSlope_continuousOn hF eta a b).mono
    (show Icc r R ⊆ Ioi 0 from fun _ hx => hr.trans_le hx.1)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  refine ⟨D * max B 0, mul_nonneg hD (le_max_right _ _), ?_⟩
  intro M x hx
  rw [second_deriv hF (hr.trans_le hx.1), abs_neg, abs_mul]
  apply mul_le_mul (hbound M _) _ (abs_nonneg _) hD
  simpa only [Real.norm_eq_abs] using (hB ⟨x, hx, rfl⟩).trans (le_max_left B 0)

/-- Local eventual exactness is stronger than pointwise second-derivative convergence. -/
theorem eventually_deriv_locally_eq {F eta a b x : ℝ} (hF : 1 < F)
    (hne : BiasOscillation.edge F eta a b x ≠ 0) (c : ℝ) :
    ∀ᶠ M in atTop, deriv (value M F eta a b c) =ᶠ[𝓝 x]
      deriv (fun y => GeneratorIdentity.value F eta a b y + c) := by
  filter_upwards [SmoothPositivePart.eventually_locally_eq_positivePart hne] with M hM
  rw [value_deriv hF, deriv_add_const', GeneratorIdentity.value_deriv hF]
  have he := hM.comp_tendsto (BiasOscillation.edge_continuous hF eta a b).continuousAt
  filter_upwards [he] with y hy
  exact congrArg (fun t => -(a ^ 2 / 2) - t) hy

theorem eventually_second_deriv_eq {F eta a b x : ℝ} (hF : 1 < F)
    (hne : BiasOscillation.edge F eta a b x ≠ 0) (c : ℝ) :
    ∀ᶠ M in atTop, deriv (deriv (value M F eta a b c)) x =
      deriv (deriv (fun y => GeneratorIdentity.value F eta a b y + c)) x := by
  filter_upwards [eventually_deriv_locally_eq hF hne c] with M hM
  exact hM.deriv_eq

private theorem scale_tendsto : Tendsto SmoothCutoff.scale atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem value_tendsto {F : ℝ} (hF : 1 < F) (eta a b c x : ℝ) :
    Tendsto (fun M => value M F eta a b c x) atTop
      (𝓝 (GeneratorIdentity.value F eta a b x + c)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun M => by simpa only [Real.norm_eq_abs] using value_abs_sub_le hF M eta a b c x)
  exact tendsto_const_nhds.div_atTop scale_tendsto

theorem deriv_tendsto {F : ℝ} (hF : 1 < F) (eta a b c x : ℝ) :
    Tendsto (fun M => deriv (value M F eta a b c) x) atTop
      (𝓝 (deriv (fun y => GeneratorIdentity.value F eta a b y + c) x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun M => by simpa only [Real.norm_eq_abs] using deriv_abs_sub_le hF M eta a b c x)
  exact tendsto_const_nhds.div_atTop scale_tendsto

theorem second_deriv_tendsto {F eta a b x : ℝ} (hF : 1 < F)
    (hne : BiasOscillation.edge F eta a b x ≠ 0) (c : ℝ) :
    Tendsto (fun M => deriv (deriv (value M F eta a b c)) x) atTop
      (𝓝 (deriv (deriv (fun y => GeneratorIdentity.value F eta a b y + c)) x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_second_deriv_eq hF hne c] with M hM
  exact hM.symm

/-- The anchor value requires no approximation, since its edge vanishes identically. -/
@[simp] theorem value_self (M : ℕ) (F eta a c : ℝ) :
    value M F eta a a c = fun x => GeneratorIdentity.value F eta a a x + c := by
  funext x
  simp [value, GeneratorIdentity.value]

theorem second_deriv_tendsto_self (F eta a c x : ℝ) :
    Tendsto (fun M => deriv (deriv (value M F eta a a c)) x) atTop
      (𝓝 (deriv (deriv (fun y => GeneratorIdentity.value F eta a a y + c)) x)) := by
  simpa only [value_self] using tendsto_const_nhds

/-- One constant controls values and both derivatives, uniformly over the smoothing scale. -/
theorem exists_compact_bound {F r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (eta a b c R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M x, x ∈ Icc r R →
      |value M F eta a b c x| ≤ K ∧ |deriv (value M F eta a b c) x| ≤ K ∧
        |deriv (deriv (value M F eta a b c)) x| ≤ K := by
  let u : ℝ → ℝ := fun x => GeneratorIdentity.value F eta a b x + c
  have hu := GeneratorIntegrability.shifted_value_C1 hF eta a b c
  have hc : Continuous (fun x => |u x| + |deriv u x| + |x|) :=
    (hu.1.continuous.abs.add hu.2.abs).add continuous_abs
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn (s := Icc r R)
  obtain ⟨S, hS, hsecond⟩ := exists_second_deriv_bound hF hr eta a b c R
  refine ⟨2 * max B 0 + 1 + S, by positivity, ?_⟩
  intro M x hx
  have hb : |u x| + |deriv u x| + |x| ≤ max B 0 := by
    have := (hB x hx).trans (le_max_left B 0)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |u x| + |deriv u x| + |x|)] using this
  have heps : 2 / SmoothCutoff.scale M ≤ (1 : ℝ) := by
    apply (div_le_one (SmoothCutoff.scale_pos M)).mpr
    unfold SmoothCutoff.scale
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hv : |value M F eta a b c x - u x| ≤ |x| := by
    apply (value_abs_sub_le hF M eta a b c x).trans
    calc
      2 * |x| / SmoothCutoff.scale M = (2 / SmoothCutoff.scale M) * |x| := by ring
      _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right heps (abs_nonneg x)
      _ = |x| := one_mul _
  have hd : |deriv (value M F eta a b c) x - deriv u x| ≤ 1 :=
    (deriv_abs_sub_le hF M eta a b c x).trans heps
  have hvtri := abs_add_le (value M F eta a b c x - u x) (u x)
  have hdtri := abs_add_le (deriv (value M F eta a b c) x - deriv u x) (deriv u x)
  rw [sub_add_cancel] at hvtri hdtri
  have hs := hsecond M x hx
  have hB0 := le_max_right B (0 : ℝ)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg x]

end Switching.SmoothBiasApproximation
