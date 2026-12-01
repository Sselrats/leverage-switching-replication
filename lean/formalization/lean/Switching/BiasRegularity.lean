import Switching.GeneratorIntegrability
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Explicit regularity bounds for the integral biases

On the nonnegative half-line, the positive edge is bounded by
`(label-anchor)*eta`. Consequently the actual value derivative is bounded
by `anchor^2/2 + (label-anchor)*eta`, giving a Lipschitz bound and linear
growth, including the clipping point. The first derivative is Lipschitz
on every compact interval contained in the positive state space.

Clamping the state at zero provides a globally Lipschitz extension which
agrees with the original bias on its state space. This is deterministic
regularity; no stochastic admissibility or Itô theorem is asserted.
-/

noncomputable section
namespace Switching.BiasRegularity
open Set MeasureTheory
open GeneratorIdentity
open scoped NNReal

/-- An explicit bound shared by all first derivatives of this one bias. -/
def slopeBound (eta anchor label : ℝ) : ℝ := anchor ^ 2 / 2 + (label - anchor) * eta

theorem slopeBound_nonneg {eta a b : ℝ} (heta : 0 ≤ eta) (hab : a ≤ b) :
    0 ≤ slopeBound eta a b :=
  add_nonneg (div_nonneg (sq_nonneg a) (by norm_num))
    (mul_nonneg (sub_nonneg.mpr hab) heta)

/-- Theta starts at one and increases on the nonnegative state space. -/
theorem theta_ge_one {F x : ℝ} (hF : 1 < F) (hx : 0 ≤ x) :
    1 ≤ ThetaKernel.theta F x := by
  have h := ThetaKernel.theta_monotone hF hx
  simpa only [ThetaKernel.theta_zero hF] using h

/-- The clipping does not increase the maximal edge slope at the entrance. -/
theorem positiveEdge_le {F eta a b x : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (hx : 0 ≤ x) :
    BiasOscillation.positiveEdge F eta a b x ≤ (b - a) * eta := by
  rcases hm with rfl | hm
  · simp
  · have htheta := theta_ge_one hF hx
    have hres : EdgeCeiling.residual (ThetaKernel.theta F) eta ((a + b) / 2) x ≤ eta := by
      unfold EdgeCeiling.residual
      nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr htheta)]
    exact max_le (mul_le_mul_of_nonneg_left hres (sub_nonneg.mpr hab))
      (mul_nonneg (sub_nonneg.mpr hab) heta)

/-- A pointwise bound on the actual first derivative, including at the crossing. -/
theorem value_deriv_abs_le {F eta a b x : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (hx : 0 ≤ x) :
    |deriv (value F eta a b) x| ≤ slopeBound eta a b := by
  rw [(value_hasDerivAt hF eta a b x).deriv]
  have hp := BiasOscillation.positiveEdge_nonneg F eta a b x
  have hb := positiveEdge_le hF heta hab hm hx
  rw [abs_of_nonpos (by nlinarith [sq_nonneg a])]
  unfold slopeBound
  linarith

/-- The derivative estimate yields a global bound between any two nonnegative states. -/
theorem value_abs_sub_le {F eta a b x y : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |value F eta a b x - value F eta a b y| ≤ slopeBound eta a b * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := value F eta a b) (s := Ici 0)
    (fun z _ => (value_hasDerivAt hF eta a b z).differentiableAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using value_deriv_abs_le hF heta hab hm hz)
    (convex_Ici 0) hy hx
  simpa only [Real.norm_eq_abs] using h

theorem value_lipschitzOnWith {F eta a b : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) :
    LipschitzOnWith (Real.toNNReal (slopeBound eta a b)) (value F eta a b) (Ici 0) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  simpa only [Real.dist_eq, Real.coe_toNNReal _ (slopeBound_nonneg heta hab)] using
    value_abs_sub_le hF heta hab hm hx hy

/-- The unshifted value vanishes at zero, giving a direct linear-growth estimate. -/
theorem value_linear_growth {F eta a b x : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (hx : 0 ≤ x) :
    |value F eta a b x| ≤ slopeBound eta a b * x := by
  have h := value_abs_sub_le hF heta hab hm hx (show (0 : ℝ) ≤ 0 from le_rfl)
  simpa [value, abs_of_nonneg hx] using h

theorem shifted_value_abs_sub_le {F eta a b x y : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (hx : 0 ≤ x) (hy : 0 ≤ y) (c : ℝ) :
    |(value F eta a b x + c) - (value F eta a b y + c)| ≤ slopeBound eta a b * |x - y| := by
  simpa only [add_sub_add_right_eq_sub] using value_abs_sub_le hF heta hab hm hx hy

theorem shifted_value_linear_growth {F eta a b x : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (hx : 0 ≤ x) (c : ℝ) :
    |value F eta a b x + c| ≤ slopeBound eta a b * x + |c| :=
  (abs_add_le _ _).trans (add_le_add (value_linear_growth hF heta hab hm hx) le_rfl)

/-- A globally defined extension for results stated on all real state values. -/
def clampedValue (F eta a b c x : ℝ) : ℝ := value F eta a b (max x 0) + c

theorem clampedValue_eq {F eta a b c x : ℝ} (hx : 0 ≤ x) :
    clampedValue F eta a b c x = value F eta a b x + c := by
  simp [clampedValue, max_eq_left hx]

private theorem positivePart_abs_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x - y))] using
    abs_max_sub_max_le_max x 0 y 0

theorem clampedValue_abs_sub_le {F eta a b : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (c x y : ℝ) :
    |clampedValue F eta a b c x - clampedValue F eta a b c y| ≤ slopeBound eta a b * |x - y| := by
  unfold clampedValue
  exact (shifted_value_abs_sub_le hF heta hab hm (le_max_right _ _) (le_max_right _ _) c).trans
    (mul_le_mul_of_nonneg_left (positivePart_abs_sub_le x y) (slopeBound_nonneg heta hab))

theorem clampedValue_lipschitzWith {F eta a b : ℝ} (hF : 1 < F) (heta : 0 ≤ eta)
    (hab : a ≤ b) (hm : a = b ∨ eta ≤ (a + b) / 2) (c : ℝ) :
    LipschitzWith (Real.toNNReal (slopeBound eta a b)) (clampedValue F eta a b c) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simpa only [Real.dist_eq, Real.coe_toNNReal _ (slopeBound_nonneg heta hab)] using
    clampedValue_abs_sub_le hF heta hab hm c x y

/-- The explicit Theta derivative is continuous away from the singular endpoint. -/
theorem thetaSlope_continuousOn {F : ℝ} (hF : 1 < F) :
    ContinuousOn (thetaSlope F) (Ioi 0) := by
  unfold thetaSlope
  exact (continuousOn_const.div continuousOn_id (fun _ hx => ne_of_gt hx)).mul
    (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).mul
      (ThetaKernel.theta_continuous hF).continuousOn))

theorem edgeSlope_continuousOn {F : ℝ} (hF : 1 < F) (eta a b : ℝ) :
    ContinuousOn (edgeSlope F eta a b) (Ioi 0) :=
  continuousOn_const.mul (thetaSlope_continuousOn hF)

/-- Before clipping, each edge is Lipschitz on every positive compact interval. -/
theorem edge_lipschitzOn_Icc {F r : ℝ} (hF : 1 < F) (hr : 0 < r) (eta a b R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (BiasOscillation.edge F eta a b) (Icc r R) := by
  have hc := (edgeSlope_continuousOn hF eta a b).mono
    (show Icc r R ⊆ Ioi 0 from fun _ hx => hr.trans_le hx.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hb : ∀ x ∈ Icc r R, ‖edgeSlope F eta a b x‖ ≤ max M 0 := by
    intro x hx
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  refine ⟨Real.toNNReal (max M 0), lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := BiasOscillation.edge F eta a b) (s := Icc r R)
    (fun z hz => (edge_hasDerivAt hF (hr.trans_le hz.1) eta a b).hasDerivWithinAt)
    hb (convex_Icc r R) hy hx
  simpa only [Real.norm_eq_abs, Real.dist_eq, Real.coe_toNNReal _ (le_max_right M 0)] using h

private theorem positivePart_lipschitzOnWith {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) : LipschitzOnWith K (fun x => max (f x) 0) s := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  have h := hf.dist_le_mul x hx y hy
  simp only [Real.dist_eq] at h ⊢
  exact (positivePart_abs_sub_le (f x) (f y)).trans h

/-- The first derivative remains Lipschitz across the clipping point on any
positive compact interval, since the positive-part operation is 1-Lipschitz.
This does not assert existence of a second derivative at the clipping point. -/
theorem value_deriv_lipschitzOn_Icc {F r : ℝ} (hF : 1 < F) (hr : 0 < r) (eta a b R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (deriv (value F eta a b)) (Icc r R) := by
  obtain ⟨K, hK⟩ := edge_lipschitzOn_Icc hF hr eta a b R
  have hp := positivePart_lipschitzOnWith hK
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx y hy
  have h := hp.dist_le_mul x hx y hy
  rw [value_deriv hF]
  simp only [Real.dist_eq] at h ⊢
  change |(-(a ^ 2 / 2) - BiasOscillation.positiveEdge F eta a b x) -
    (-(a ^ 2 / 2) - BiasOscillation.positiveEdge F eta a b y)| ≤ _
  rw [show (-(a ^ 2 / 2) - BiasOscillation.positiveEdge F eta a b x) -
      (-(a ^ 2 / 2) - BiasOscillation.positiveEdge F eta a b y) =
      BiasOscillation.positiveEdge F eta a b y - BiasOscillation.positiveEdge F eta a b x by ring,
    abs_sub_comm]
  exact h

/-- The derivative is locally Lipschitz on the positive state space. -/
theorem value_deriv_locallyLipschitzOn {F : ℝ} (hF : 1 < F) (eta a b : ℝ) :
    LocallyLipschitzOn (Ioi 0) (deriv (value F eta a b)) := by
  intro x hx
  change 0 < x at hx
  obtain ⟨K, hK⟩ := value_deriv_lipschitzOn_Icc hF (by linarith : 0 < x / 2) eta a b (2 * x)
  exact ⟨K, Icc (x / 2) (2 * x),
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), hK⟩

theorem shifted_value_deriv_lipschitzOn_Icc {F r : ℝ} (hF : 1 < F) (hr : 0 < r)
    (eta a b c R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (deriv (fun x => value F eta a b x + c)) (Icc r R) := by
  simpa only [deriv_add_const'] using value_deriv_lipschitzOn_Icc hF hr eta a b R

end Switching.BiasRegularity
