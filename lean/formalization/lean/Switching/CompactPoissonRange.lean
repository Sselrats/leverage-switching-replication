import Switching.CompactBalance
import Switching.GreenPoisson
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# A bounded Poisson solution for a compact source of zero Gamma mean

For an actual positive compact test `g`, set
`P_g(x) = integral 0..x g(y)*density(y)`, `v_g = P_g/q`, and
`u_g(x) = integral 0..x v_g`. These functions are explicitly constructed.
The solution is globally C2, vanishes near the nonpositive half-line, and
satisfies the actual CIR generator equation on positive states.

When the source has zero Gamma mean, `P_g` and `v_g` have positive compact
support. Consequently both `u_g` and its first derivative are bounded.
No property, moment, or density of an unknown stationary measure is used.
-/

noncomputable section

namespace Switching.CompactPoissonRange

open Set MeasureTheory Filter
open scoped Topology Interval

def sourceDensity (F : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x * GammaMeasure.density F x

def weightedPrimitive (F : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in 0..x, sourceDensity F g y

def poissonSlope (F : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  weightedPrimitive F g x / GreenPoisson.flux F x

def solution (F : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in 0..x, poissonSlope F g y

/-- A compact positive support is contained strictly between two positive
finite bounds. This also covers the empty support. -/
theorem exists_support_bounds (g : CompactBalance.TestFunction) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport g ⊆ Ioo a b := by
  obtain ⟨l, hl, hlower⟩ := g.compact.isCompact.exists_forall_le'
    (f := fun x : ℝ => x) continuousOn_id (fun x hx => g.positive hx)
  obtain ⟨B, hB⟩ := g.compact.isCompact.bddAbove
  refine ⟨l / 2, max (B + 1) (l + 1), by linarith, ?_, ?_⟩
  · have := le_max_right (B + 1) (l + 1)
    linarith
  · intro x hx
    have hlow := hlower x hx
    have hu := hB hx
    exact ⟨by linarith, lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩

theorem sourceDensity_continuous {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction) :
    Continuous (sourceDensity F g) :=
  g.smooth.continuous.mul (GammaMeasure.density_continuous hF)

theorem sourceDensity_compact (F : ℝ) (g : CompactBalance.TestFunction) :
    HasCompactSupport (sourceDensity F g) := g.compact.mul_right

theorem sourceDensity_integrable {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction) :
    Integrable (sourceDensity F g) :=
  (sourceDensity_continuous hF g).integrable_of_hasCompactSupport (sourceDensity_compact F g)

theorem integral_sourceDensity {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction) :
    (∫ x, sourceDensity F g x) = ∫ x, g x ∂GammaMeasure.law F := by
  rw [GammaMeasure.integral_law hF]
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  have hzero : g x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hg => hx (g.positive hg))
  simp only [sourceDensity, hzero, zero_mul]

theorem weightedPrimitive_hasDerivAt {F : ℝ} (hF : 1 < F)
    (g : CompactBalance.TestFunction) (x : ℝ) :
    HasDerivAt (weightedPrimitive F g) (sourceDensity F g x) x :=
  ((sourceDensity_continuous hF g).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem weightedPrimitive_contDiff_one {F : ℝ} (hF : 1 < F)
    (g : CompactBalance.TestFunction) : ContDiff ℝ 1 (weightedPrimitive F g) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (weightedPrimitive_hasDerivAt hF g x).differentiableAt, ?_⟩
  have heq : deriv (weightedPrimitive F g) = sourceDensity F g :=
    funext fun x => (weightedPrimitive_hasDerivAt hF g x).deriv
  rw [heq]
  exact sourceDensity_continuous hF g

theorem source_zero_of_le {a b x : ℝ} (g : CompactBalance.TestFunction)
    (hs : tsupport g ⊆ Ioo a b) (hx : x ≤ a) : g x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun hg => (hs hg).1.not_ge hx)

theorem weightedPrimitive_zero_of_le (F : ℝ) {a b x : ℝ} (g : CompactBalance.TestFunction)
    (ha : 0 < a) (hs : tsupport g ⊆ Ioo a b) (hx : x ≤ a) :
    weightedPrimitive F g x = 0 := by
  apply intervalIntegral.integral_zero_ae
  apply Eventually.of_forall
  intro y hy
  have hy' : y ≤ a := hy.2.trans (max_le ha.le hx)
  simp only [sourceDensity, source_zero_of_le g hs hy', zero_mul]

theorem weightedPrimitive_zero_of_ge {F a b x : ℝ} (hF : 1 < F)
    (g : CompactBalance.TestFunction) (ha : 0 < a) (hs : tsupport g ⊆ Ioo a b)
    (hmean : (∫ y, g y ∂GammaMeasure.law F) = 0) (hx : b ≤ x) :
    weightedPrimitive F g x = 0 := by
  unfold weightedPrimitive
  rw [intervalIntegral.integral_eq_integral_of_support_subset,
    integral_sourceDensity hF g, hmean]
  intro y hy
  have hgy : g y ≠ 0 := fun hz => hy (by simp only [sourceDensity, hz, zero_mul])
  have hyI := hs (subset_tsupport g hgy)
  exact ⟨ha.trans hyI.1, hyI.2.le.trans hx⟩

theorem weightedPrimitive_support {F a b : ℝ} (hF : 1 < F)
    (g : CompactBalance.TestFunction) (ha : 0 < a) (hs : tsupport g ⊆ Ioo a b)
    (hmean : (∫ y, g y ∂GammaMeasure.law F) = 0) :
    tsupport (weightedPrimitive F g) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra hn
    exact hx (weightedPrimitive_zero_of_le F g ha hs (le_of_not_ge hn))
  · by_contra hn
    exact hx (weightedPrimitive_zero_of_ge hF g ha hs hmean (le_of_not_ge hn))

theorem poissonSlope_zero_of_le (F : ℝ) {a b x : ℝ} (g : CompactBalance.TestFunction)
    (ha : 0 < a) (hs : tsupport g ⊆ Ioo a b) (hx : x ≤ a) :
    poissonSlope F g x = 0 := by
  simp only [poissonSlope, weightedPrimitive_zero_of_le F g ha hs hx, zero_div]

theorem poissonSlope_compact {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction)
    (hmean : (∫ y, g y ∂GammaMeasure.law F) = 0) :
    HasCompactSupport (poissonSlope F g) := by
  obtain ⟨a, b, ha, _, hs⟩ := exists_support_bounds g
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Icc a b)
  intro x hx
  apply weightedPrimitive_support hF g ha hs hmean
  apply subset_tsupport
  intro hz
  exact hx (by simp only [poissonSlope, hz, zero_div])

/-- The apparent division singularity is absent: the numerator vanishes
on a neighborhood of the entire nonpositive half-line. -/
theorem poissonSlope_contDiff_one {F : ℝ} (hF : 1 < F)
    (g : CompactBalance.TestFunction) : ContDiff ℝ 1 (poissonSlope F g) := by
  obtain ⟨a, b, ha, _, hs⟩ := exists_support_bounds g
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · exact (weightedPrimitive_contDiff_one hF g).contDiffAt.div
      (GammaStationarity.flux_contDiffAt F hx) (GreenPoisson.flux_pos hF hx).ne'
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds (lt_of_le_of_lt (le_of_not_gt hx) ha)] with y hy
    exact poissonSlope_zero_of_le F g ha hs hy.le

theorem solution_hasDerivAt {F : ℝ} (hF : 1 < F)
    (g : CompactBalance.TestFunction) (x : ℝ) :
    HasDerivAt (solution F g) (poissonSlope F g x) x :=
  ((poissonSlope_contDiff_one hF g).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem solution_deriv {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction) :
    deriv (solution F g) = poissonSlope F g :=
  funext fun x => (solution_hasDerivAt hF g x).deriv

theorem solution_contDiff_two {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction) :
    ContDiff ℝ 2 (solution F g) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (solution_hasDerivAt hF g x).differentiableAt, by norm_num, ?_⟩
  rw [solution_deriv hF g]
  exact poissonSlope_contDiff_one hF g

theorem solution_zero_of_le (F : ℝ) {a b x : ℝ} (g : CompactBalance.TestFunction)
    (ha : 0 < a) (hs : tsupport g ⊆ Ioo a b) (hx : x ≤ a) : solution F g x = 0 := by
  apply intervalIntegral.integral_zero_ae
  apply Eventually.of_forall
  intro y hy
  exact poissonSlope_zero_of_le F g ha hs (hy.2.trans (max_le ha.le hx))

theorem solution_zero_near_zero {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → solution F g x = 0 ∧ deriv (solution F g) x = 0 := by
  obtain ⟨a, b, ha, _, hs⟩ := exists_support_bounds g
  refine ⟨a, ha, fun x hx => ⟨solution_zero_of_le F g ha hs hx, ?_⟩⟩
  rw [solution_deriv hF g]
  exact poissonSlope_zero_of_le F g ha hs hx

theorem poissonSlope_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (g : CompactBalance.TestFunction) :
    HasDerivAt (poissonSlope F g)
      ((sourceDensity F g x * GreenPoisson.flux F x - weightedPrimitive F g x *
        ((1 - x) * GammaMeasure.density F x)) / GreenPoisson.flux F x ^ 2) x :=
  (weightedPrimitive_hasDerivAt hF g x).div (GreenPoisson.flux_hasDerivAt hF hx)
    (GreenPoisson.flux_pos hF hx).ne'

/-- This identity is derived from the actual first and second derivatives. -/
theorem generator_solution {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (g : CompactBalance.TestFunction) :
    GeneratorIdentity.generator F (solution F g) x = g x := by
  unfold GeneratorIdentity.generator
  rw [solution_deriv hF g, (poissonSlope_hasDerivAt hF hx g).deriv]
  have hq : GreenPoisson.flux F x = x * GammaMeasure.density F x / F := rfl
  unfold poissonSlope sourceDensity
  rw [hq]
  have hF0 := (ThetaKernel.parameter_pos hF).ne'
  have hf0 := (GammaMeasure.density_pos hF hx).ne'
  field_simp
  ring

/-- Zero mean makes the slope compactly supported, hence integrable against
Lebesgue measure and sufficient to bound its primitive on the whole line. -/
theorem solution_bounded {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction)
    (hmean : (∫ y, g y ∂GammaMeasure.law F) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |solution F g x| ≤ B ∧ |deriv (solution F g) x| ≤ B := by
  have hc := (poissonSlope_contDiff_one hF g).continuous
  have hs := poissonSlope_compact hF g hmean
  have hi : Integrable (poissonSlope F g) := hc.integrable_of_hasCompactSupport hs
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuous hc
  let V : ℝ := ∫ y, ‖poissonSlope F g y‖
  refine ⟨max V (max D 0), (le_max_right D 0).trans (le_max_right _ _), ?_⟩
  intro x
  constructor
  · have hb : ‖solution F g x‖ ≤ V :=
      intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        (setIntegral_le_integral hi.norm (Eventually.of_forall fun y => norm_nonneg _))
    exact (show |solution F g x| ≤ V by simpa only [Real.norm_eq_abs] using hb).trans
      (le_max_left _ _)
  · rw [solution_deriv hF g]
    exact (show |poissonSlope F g x| ≤ D by simpa only [Real.norm_eq_abs] using hD x).trans
      ((le_max_left D 0).trans (le_max_right _ _))

/-- A complete Poisson witness for the stationary-measure uniqueness proof.
All regularity, boundedness, boundary vanishing, and operator properties
are proved for the explicit integral construction. -/
theorem exists_solution {F : ℝ} (hF : 1 < F) (g : CompactBalance.TestFunction)
    (hmean : (∫ x, g x ∂GammaMeasure.law F) = 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x, |u x| ≤ B ∧ |deriv u x| ≤ B) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ x, x ≤ δ → u x = 0 ∧ deriv u x = 0) ∧
      (∀ x, 0 < x → GeneratorIdentity.generator F u x = g x) :=
  ⟨solution F g, solution_contDiff_two hF g, solution_bounded hF g hmean,
    solution_zero_near_zero hF g, fun _ hx => generator_solution hF hx g⟩

end Switching.CompactPoissonRange

end
