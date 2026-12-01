import Switching.BiasOscillation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit CIR differential identities and integral-bias generator bounds

These are analytic statements about the explicit density, cumulative
integral, flux, and integral biases. The differential operator has drift
`1-x` and second-order coefficient `x/F`, as in the manuscript.
No SDE, Itô formula, invariant-law identification, or stochastic verification
is asserted.
-/

noncomputable section
namespace Switching.GeneratorIdentity
open MeasureTheory Set Filter
open scoped Topology

/-- The derivative of the explicit density away from zero. -/
theorem density_hasDerivAt (C F : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (CIRRatio.density C F)
      (CIRRatio.density C F x * ((F - 1) / x - F)) x := by
  have hp := Real.hasDerivAt_rpow_const (p := F - 1) (Or.inl hx.ne')
  have he := ((hasDerivAt_id x).const_mul (-F)).exp
  have hd := (hp.const_mul C).mul he
  change HasDerivAt (fun y => C * y ^ (F - 1) * Real.exp (-F * y)) _ x
  convert hd using 1
  · rfl
  · dsimp only [id_eq]
    rw [Real.rpow_sub_one hx.ne' (F - 1)]
    unfold CIRRatio.density
    field_simp
    ring

/-- The density-flux identity `q'=(1-x)f` is obtained by actual differentiation. -/
theorem flux_hasDerivAt (C : ℝ) {F x : ℝ} (hF : F ≠ 0) (hx : 0 < x) :
    HasDerivAt (CIRRatio.flux C F) ((1 - x) * CIRRatio.density C F x) x := by
  have hd := ((hasDerivAt_id x).mul (density_hasDerivAt C F hx)).div_const F
  change HasDerivAt (fun y => y * CIRRatio.density C F y / F) _ x
  convert hd using 1
  · rfl
  · dsimp only [id_eq]
    field_simp
    ring

/-- Fundamental theorem of calculus for the cumulative integral. -/
theorem cumulative_hasDerivAt (C : ℝ) {F : ℝ} (hF : 1 < F) (x : ℝ) :
    HasDerivAt (CIRRatio.cumulative C F) (CIRRatio.density C F x) x := by
  have hc := CIRRatio.density_continuous hF C
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 x) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The explicit ratio differential identity on the positive state space. -/
theorem theta_hasDerivAt_ratio {C F x : ℝ} (hC : C ≠ 0) (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (ThetaKernel.theta F)
      ((CIRRatio.density C F x / CIRRatio.flux C F x) *
        (1 - (1 - x) * ThetaKernel.theta F x)) x := by
  have hF0 := (ThetaKernel.parameter_pos hF).ne'
  have hq0 : CIRRatio.flux C F x ≠ 0 := by
    unfold CIRRatio.flux
    exact div_ne_zero (mul_ne_zero hx.ne' (CIRRatio.density_ne_zero hC hx)) hF0
  have hd := (cumulative_hasDerivAt C hF x).div (flux_hasDerivAt C hF0 hx) hq0
  have heq : ThetaKernel.theta F =ᶠ[𝓝 x]
      (fun y => CIRRatio.cumulative C F y / CIRRatio.flux C F y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (CIRRatio.cumulative_div_flux C F y hC hF0 hy).symm
  have hP : CIRRatio.cumulative C F x = ThetaKernel.theta F x * CIRRatio.flux C F x :=
    (div_eq_iff hq0).mp (CIRRatio.cumulative_div_flux C F x hC hF0 hx)
  convert hd.congr_of_eventuallyEq heq using 1
  rw [hP]
  field_simp

/-- A normalization-independent form of the same derivative. -/
def thetaSlope (F x : ℝ) : ℝ := F / x * (1 - (1 - x) * ThetaKernel.theta F x)

theorem theta_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasDerivAt (ThetaKernel.theta F) (thetaSlope F x) x := by
  have hd := theta_hasDerivAt_ratio (C := 1) one_ne_zero hF hx
  have hq : CIRRatio.density 1 F x / CIRRatio.flux 1 F x = F / x := by
    unfold CIRRatio.flux
    field_simp [CIRRatio.density_ne_zero one_ne_zero hx]
  simpa only [hq, thetaSlope] using hd

/-- The differential operator, applied to actual first and second derivatives. -/
def generator (F : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * deriv u x + (x / F) * deriv (deriv u) x

/-- The zero-fee running reward. -/
def reward (eta label x : ℝ) : ℝ := eta * label - label ^ 2 * x / 2

/-- The full bias used in the common-strip certificate, before constant shifts. -/
def value (F eta anchor label x : ℝ) : ℝ :=
  -(anchor ^ 2 / 2) * x + BiasOscillation.bias F eta anchor label x

/-- The derivative of the unclipped edge. -/
def edgeSlope (F eta a b x : ℝ) : ℝ :=
  -(b - a) * ((a + b) / 2 - eta) * thetaSlope F x

theorem edge_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta a b : ℝ) :
    HasDerivAt (BiasOscillation.edge F eta a b) (edgeSlope F eta a b x) x := by
  have hd := (((theta_hasDerivAt hF hx).const_mul ((a + b) / 2 - eta)).const_sub
    ((a + b) / 2)).const_mul (b - a)
  convert hd using 1
  · rfl
  · unfold edgeSlope
    ring

theorem thetaSlope_nonneg {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    0 ≤ thetaSlope F x := by
  rw [← (theta_hasDerivAt hF hx).deriv]
  exact (ThetaKernel.theta_monotone hF).deriv_nonneg

theorem edgeSlope_nonpos {F eta a b x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hab : a ≤ b) (hm : eta ≤ (a + b) / 2) : edgeSlope F eta a b x ≤ 0 := by
  unfold edgeSlope
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hab))
      (sub_nonneg.mpr hm)) (thetaSlope_nonneg hF hx)

/-- The edge satisfies the first-order flux equation with the actual reward difference. -/
theorem edge_drift_identity {F x : ℝ} (hF : F ≠ 0) (hx : 0 < x) (eta a b : ℝ) :
    (1 - x) * BiasOscillation.edge F eta a b x + (x / F) * edgeSlope F eta a b x =
      reward eta b x - reward eta a x := by
  unfold BiasOscillation.edge EdgeCeiling.residual edgeSlope thetaSlope reward
  field_simp
  ring

theorem positiveEdge_hasDerivAt_of_pos {F eta a b x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hpos : 0 < BiasOscillation.edge F eta a b x) :
    HasDerivAt (BiasOscillation.positiveEdge F eta a b) (edgeSlope F eta a b x) x := by
  apply (edge_hasDerivAt hF hx eta a b).congr_of_eventuallyEq
  filter_upwards [(BiasOscillation.edge_continuous hF eta a b).continuousAt.eventually
    (eventually_gt_nhds hpos)] with y hy
  exact max_eq_left hy.le

theorem positiveEdge_hasDerivAt_of_neg {F eta a b x : ℝ} (hF : 1 < F)
    (hneg : BiasOscillation.edge F eta a b x < 0) :
    HasDerivAt (BiasOscillation.positiveEdge F eta a b) 0 x := by
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [(BiasOscillation.edge_continuous hF eta a b).continuousAt.eventually
    (eventually_lt_nhds hneg)] with y hy
  exact max_eq_right hy.le

/-- The integral bias is differentiable even at its clipping point. -/
theorem bias_hasDerivAt {F : ℝ} (hF : 1 < F) (eta a b x : ℝ) :
    HasDerivAt (BiasOscillation.bias F eta a b) (-BiasOscillation.positiveEdge F eta a b x) x := by
  have hc := BiasOscillation.positiveEdge_continuous hF eta a b
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).neg

theorem value_hasDerivAt {F : ℝ} (hF : 1 < F) (eta a b x : ℝ) :
    HasDerivAt (value F eta a b) (-(a ^ 2 / 2) - BiasOscillation.positiveEdge F eta a b x) x := by
  convert ((hasDerivAt_id x).const_mul (-(a ^ 2 / 2))).add
    (bias_hasDerivAt hF eta a b x) using 1
  · rfl
  · simp [sub_eq_add_neg]

theorem value_deriv {F : ℝ} (hF : 1 < F) (eta a b : ℝ) :
    deriv (value F eta a b) = fun x => -(a ^ 2 / 2) - BiasOscillation.positiveEdge F eta a b x :=
  funext (fun x => (value_hasDerivAt hF eta a b x).deriv)

/-- Differentiability and a continuous first derivative hold on the entire real line,
including the pair crossing. No second derivative at the crossing is asserted. -/
theorem value_C1 {F : ℝ} (hF : 1 < F) (eta a b : ℝ) :
    Differentiable ℝ (value F eta a b) ∧ Continuous (deriv (value F eta a b)) := by
  constructor
  · exact fun x => (value_hasDerivAt hF eta a b x).differentiableAt
  · rw [value_deriv hF]
    exact continuous_const.sub (BiasOscillation.positiveEdge_continuous hF eta a b)

theorem value_second_hasDerivAt_of_pos {F eta a b x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hpos : 0 < BiasOscillation.edge F eta a b x) :
    HasDerivAt (deriv (value F eta a b)) (-edgeSlope F eta a b x) x := by
  rw [value_deriv hF]
  exact (positiveEdge_hasDerivAt_of_pos hF hx hpos).const_sub (-(a ^ 2 / 2))

theorem value_second_hasDerivAt_of_neg {F eta a b x : ℝ} (hF : 1 < F)
    (hneg : BiasOscillation.edge F eta a b x < 0) :
    HasDerivAt (deriv (value F eta a b)) 0 x := by
  rw [value_deriv hF]
  simpa using (positiveEdge_hasDerivAt_of_neg hF hneg).const_sub (-(a ^ 2 / 2))

/-- Before clipping, the generator equation holds exactly. -/
theorem generator_value_eq_of_pos {F eta a b x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hpos : 0 < BiasOscillation.edge F eta a b x) :
    generator F (value F eta a b) x + reward eta b x = PairCost.meanReward eta a := by
  have he := edge_drift_identity (ThetaKernel.parameter_pos hF).ne' hx eta a b
  unfold generator
  rw [(value_hasDerivAt hF eta a b x).deriv, (value_second_hasDerivAt_of_pos hF hx hpos).deriv]
  have hp : BiasOscillation.positiveEdge F eta a b x = BiasOscillation.edge F eta a b x :=
    max_eq_left hpos.le
  rw [hp]
  unfold reward PairCost.meanReward at *
  nlinarith

/-- On the clipped tail, the later label's reward is no larger than the anchor's.
This is derived from the edge equation and monotonicity of Theta. -/
theorem reward_le_of_edge_nonpos {F eta a b x : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hx : 0 < x) (hab : a < b) (hm : eta < (a + b) / 2)
    (hedge : BiasOscillation.edge F eta a b x ≤ 0) :
    reward eta b x ≤ reward eta a x := by
  by_cases hx1 : x ≤ 1
  · have he := edge_drift_identity (ThetaKernel.parameter_pos hF).ne' hx eta a b
    have hs := edgeSlope_nonpos hF hx hab.le hm.le
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx1) hedge
    have h2 := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hx.le (ThetaKernel.parameter_pos hF).le) hs
    linarith
  · have hmid : 0 < (a + b) / 2 := heta.trans hm
    have hprod := mul_le_mul_of_nonneg_left (le_of_not_ge hx1) hmid.le
    have hrew : reward eta b x - reward eta a x = (b - a) * (eta - ((a + b) / 2) * x) := by
      unfold reward
      ring
    rw [← sub_nonpos, hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) (by linarith)

/-- Classical generator inequality away from the single clipping point. -/
theorem generator_value_le_of_edge_ne_zero {F eta a b x : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hx : 0 < x) (hab : a < b) (hm : eta < (a + b) / 2)
    (hne : BiasOscillation.edge F eta a b x ≠ 0) :
    generator F (value F eta a b) x + reward eta b x ≤ PairCost.meanReward eta a := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hrew := reward_le_of_edge_nonpos hF heta hx hab hm hneg.le
    unfold generator
    rw [(value_hasDerivAt hF eta a b x).deriv, (value_second_hasDerivAt_of_neg hF hneg).deriv]
    have hp : BiasOscillation.positiveEdge F eta a b x = 0 := max_eq_right hneg.le
    rw [hp]
    unfold reward PairCost.meanReward at *
    nlinarith
  · exact (generator_value_eq_of_pos hF hx hpos).le

/-- The product identity `(q*u')'=f*A(u)` for the explicit differential operator. -/
theorem flux_deriv_hasDerivAt (C : ℝ) {F x : ℝ} {u : ℝ → ℝ}
    (hF : F ≠ 0) (hx : 0 < x) (hdu : DifferentiableAt ℝ (deriv u) x) :
    HasDerivAt (fun y => CIRRatio.flux C F y * deriv u y)
      (CIRRatio.density C F x * generator F u x) x := by
  convert (flux_hasDerivAt C hF hx).mul hdu.hasDerivAt using 1
  unfold generator CIRRatio.flux
  ring

/-- There is exactly one clipping point; uniqueness follows from strict
monotonicity of the concrete Theta function. -/
theorem exists_unique_positive_edge_zero {F eta a b : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hab : a < b) (hm : eta < (a + b) / 2) :
    ∃ z : ℝ, 0 < z ∧ ∀ x : ℝ, BiasOscillation.edge F eta a b x = 0 ↔ x = z := by
  obtain ⟨z, hz, _, hcross⟩ := EdgeCeiling.exists_positive_crossing
    (ThetaKernel.theta F) eta (F / (F + 1)) ((a + b) / 2) heta
    (ThetaKernel.tangent_coefficient_pos hF) hm (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_zero hF) (fun _ hy => ThetaKernel.theta_strict_tangent hF hy)
  refine ⟨z, hz, ?_⟩
  intro x
  have hequiv : BiasOscillation.edge F eta a b x = 0 ↔
      ThetaKernel.theta F x = ((a + b) / 2) / ((a + b) / 2 - eta) := by
    unfold BiasOscillation.edge EdgeCeiling.residual
    rw [mul_eq_zero, or_iff_right (sub_pos.mpr hab).ne']
    constructor
    · intro h
      apply (eq_div_iff (sub_pos.mpr hm).ne').mpr
      nlinarith
    · intro h
      have hh := (eq_div_iff (sub_pos.mpr hm).ne').mp h
      nlinarith
  rw [hequiv, ← hcross]
  exact (ThetaKernel.theta_strictMono hF).injective.eq_iff

/-- A classical second derivative exists at every positive state except the
single clipping point. -/
theorem value_twice_differentiable_away {F eta a b x : ℝ} (hF : 1 < F)
    (hx : 0 < x) (hne : BiasOscillation.edge F eta a b x ≠ 0) :
    DifferentiableAt ℝ (value F eta a b) x ∧ DifferentiableAt ℝ (deriv (value F eta a b)) x := by
  refine ⟨(value_hasDerivAt hF eta a b x).differentiableAt, ?_⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact (value_second_hasDerivAt_of_neg hF hneg).differentiableAt
  · exact (value_second_hasDerivAt_of_pos hF hx hpos).differentiableAt

/-- The actual generator inequality holds almost everywhere on the positive
state space; the null exceptional set is the unique pair crossing. -/
theorem generator_value_le_ae {F eta a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hab : a < b) (hm : eta < (a + b) / 2) :
    ∀ᵐ x ∂volume.restrict (Ioi 0),
      generator F (value F eta a b) x + reward eta b x ≤ PairCost.meanReward eta a := by
  obtain ⟨z, _, hzero⟩ := exists_unique_positive_edge_zero hF heta hab hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    (volume.restrict (Ioi (0 : ℝ))).ae_ne z] with x hx hxne
  exact generator_value_le_of_edge_ne_zero hF heta hx hab hm
    (fun he => hxne ((hzero x).mp he))

/-- At the anchor label itself there is no clipping point, and the generator
identity is exact at every state. -/
theorem generator_value_self {F : ℝ} (hF : 1 < F) (eta a x : ℝ) :
    generator F (value F eta a a) x + reward eta a x = PairCost.meanReward eta a := by
  have hsecond : HasDerivAt (deriv (value F eta a a)) 0 x := by
    rw [value_deriv hF]
    simpa using hasDerivAt_const x (-(a ^ 2 / 2))
  unfold generator
  rw [(value_hasDerivAt hF eta a a x).deriv, hsecond.deriv,
    BiasOscillation.positiveEdge_self]
  unfold reward PairCost.meanReward
  ring

/-- The anchor and later labels are covered in one statement for a finite-menu
certificate. All analytic premises come from the manuscript's parameter regime. -/
theorem generator_value_le_ae_of_le {F eta a b : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hab : a ≤ b) (hm : a = b ∨ eta < (a + b) / 2) :
    ∀ᵐ x ∂volume.restrict (Ioi 0),
      generator F (value F eta a b) x + reward eta b x ≤ PairCost.meanReward eta a := by
  by_cases heq : a = b
  · subst b
    exact Eventually.of_forall (fun x => (generator_value_self hF eta a x).le)
  · exact generator_value_le_ae hF heta (lt_of_le_of_ne hab heq) (hm.resolve_left heq)

end Switching.GeneratorIdentity
