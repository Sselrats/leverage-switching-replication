import Switching.EdgeCeiling
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The actual beta-weighted exponential kernel

For a real parameter `F > 1`, this file defines the integral representation
`Theta_F(x) = F * integral (t^(F-1) * exp(F*x*(1-t)))` on `[0,1]` from
Supplement `sup:lem:theta`. It computes the mass and first moment of the
weight, proves continuity and strict monotonicity, and integrates the strict
exponential tangent inequality to obtain the strict affine lower bound.
Differentiation under the integral proves `Theta_F'(0) = F/(F+1)`.

These conclusions supply the hypotheses of `Switching.EdgeCeiling` for this
specific integral. Neither the identification with the CIR ratio `P/q`, the
hypergeometric series, nor higher-derivative formulae are asserted here.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Switching.ThetaKernel

def kernel (F x t : ℝ) : ℝ := t ^ (F - 1) * Real.exp (F * x * (1 - t))

def kernelDerivative (F x t : ℝ) : ℝ := kernel F x t * (F * (1 - t))

/-- The actual integral representation; no convexity or tangent bound is built in. -/
def theta (F x : ℝ) : ℝ := F * ∫ t in (0 : ℝ)..1, kernel F x t

lemma parameter_pos {F : ℝ} (hF : 1 < F) : 0 < F := by linarith

theorem tangent_coefficient_pos {F : ℝ} (hF : 1 < F) : 0 < F / (F + 1) := by
  exact div_pos (parameter_pos hF) (by linarith)

theorem weight_continuous {F : ℝ} (hF : 1 < F) :
    Continuous (fun t : ℝ => t ^ (F - 1)) :=
  Real.continuous_rpow_const (by linarith)

theorem kernel_joint_continuous {F : ℝ} (hF : 1 < F) :
    Continuous (Function.uncurry (kernel F)) := by
  change Continuous (fun p : ℝ × ℝ => p.2 ^ (F - 1) * Real.exp (F * p.1 * (1 - p.2)))
  exact ((weight_continuous hF).comp continuous_snd).mul
    (Real.continuous_exp.comp
      ((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_snd)))

theorem kernel_continuous {F : ℝ} (hF : 1 < F) (x : ℝ) :
    Continuous (kernel F x) := by
  exact (kernel_joint_continuous hF).comp (continuous_const.prodMk continuous_id)

theorem kernel_intervalIntegrable {F : ℝ} (hF : 1 < F) (x : ℝ) :
    IntervalIntegrable (kernel F x) volume 0 1 :=
  (kernel_continuous hF x).intervalIntegrable 0 1

theorem kernel_hasDerivAt (F x t : ℝ) :
    HasDerivAt (fun y => kernel F y t) (kernelDerivative F x t) x := by
  have hd := (((hasDerivAt_id x).const_mul F).mul_const (1 - t)).exp.const_mul (t ^ (F - 1))
  simpa only [kernel, kernelDerivative, id_eq, mul_one, mul_assoc] using hd

theorem kernelDerivative_joint_continuous {F : ℝ} (hF : 1 < F) :
    Continuous (Function.uncurry (kernelDerivative F)) := by
  exact (kernel_joint_continuous hF).mul
    (continuous_const.mul (continuous_const.sub continuous_snd))

theorem kernelDerivative_continuous {F : ℝ} (hF : 1 < F) (x : ℝ) :
    Continuous (kernelDerivative F x) :=
  (kernelDerivative_joint_continuous hF).comp (continuous_const.prodMk continuous_id)

theorem theta_continuous {F : ℝ} (hF : 1 < F) : Continuous (theta F) := by
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (kernel_joint_continuous hF) 0 1)

theorem theta_continuousOn {F : ℝ} (hF : 1 < F) : ContinuousOn (theta F) (Ici 0) :=
  (theta_continuous hF).continuousOn

/-- The elementary power integral used in both beta-weight moments. -/
theorem integral_rpow_zero_one {p : ℝ} (hp : 0 ≤ p) :
    (∫ t in (0 : ℝ)..1, t ^ p) = 1 / (p + 1) := by
  rw [integral_rpow (Or.inl (by linarith : -1 < p))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]

theorem integral_weight {F : ℝ} (hF : 1 < F) :
    (∫ t in (0 : ℝ)..1, t ^ (F - 1)) = 1 / F := by
  simpa only [sub_add_cancel] using integral_rpow_zero_one (p := F - 1) (by linarith)

theorem normalized_mass {F : ℝ} (hF : 1 < F) :
    F * (∫ t in (0 : ℝ)..1, t ^ (F - 1)) = 1 := by
  rw [integral_weight hF]
  exact mul_one_div_cancel (ne_of_gt (parameter_pos hF))

theorem theta_zero {F : ℝ} (hF : 1 < F) : theta F 0 = 1 := by
  simpa only [theta, kernel, mul_zero, zero_mul, Real.exp_zero, mul_one] using
    normalized_mass hF

/-- The unnormalized first moment of the distance from the upper endpoint. -/
theorem integral_weight_distance {F : ℝ} (hF : 1 < F) :
    (∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t)) = 1 / F - 1 / (F + 1) := by
  have hw : IntervalIntegrable (fun t : ℝ => t ^ (F - 1)) volume 0 1 :=
    (weight_continuous hF).intervalIntegrable 0 1
  have hp : IntervalIntegrable (fun t : ℝ => t ^ F) volume 0 1 :=
    (Real.continuous_rpow_const (parameter_pos hF).le).intervalIntegrable 0 1
  calc
    (∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t)) =
        ∫ t in (0 : ℝ)..1, t ^ (F - 1) - t ^ F := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := (by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
        : t ∈ Icc (0 : ℝ) 1).1
      have hr : t ^ F = t ^ (F - 1) * t := by
        simpa only [sub_add_cancel] using
          (Real.rpow_add_one' ht0 (show (F - 1) + 1 ≠ 0 by linarith))
      change t ^ (F - 1) * (1 - t) = t ^ (F - 1) - t ^ F
      rw [hr]
      ring
    _ = (∫ t in (0 : ℝ)..1, t ^ (F - 1)) - ∫ t in (0 : ℝ)..1, t ^ F :=
      intervalIntegral.integral_sub hw hp
    _ = 1 / F - 1 / (F + 1) := by
      rw [integral_weight hF, integral_rpow_zero_one (parameter_pos hF).le]

/-- The normalized first moment, including the factor `F` in the exponent. -/
theorem normalized_first_moment {F : ℝ} (hF : 1 < F) :
    F * (∫ t in (0 : ℝ)..1, t ^ (F - 1) * (F * (1 - t))) = F / (F + 1) := by
  have heq : (fun t : ℝ => t ^ (F - 1) * (F * (1 - t))) =
      (fun t : ℝ => F * (t ^ (F - 1) * (1 - t))) := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_weight_distance hF]
  field_simp [ne_of_gt (parameter_pos hF), show F + 1 ≠ 0 by linarith]
  ring

/-- Differentiation under the actual integral. A common local derivative bound
is obtained from joint continuity on the compact rectangle `[-1,1] × [0,1]`;
the exact resulting derivative is the already computed normalized first moment. -/
theorem theta_hasDerivAt_zero {F : ℝ} (hF : 1 < F) :
    HasDerivAt (theta F) (F / (F + 1)) 0 := by
  have hcompact : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image
    (kernelDerivative_joint_continuous hF).norm.continuousOn
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ uIoc (0 : ℝ) 1 →
      ∀ x ∈ Ioo (-1 : ℝ) 1, ‖kernelDerivative F x t‖ ≤ M := by
    apply Eventually.of_forall
    intro t ht x hx
    have htclosed : t ∈ Icc (0 : ℝ) 1 := by
      apply Ioc_subset_Icc_self
      simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
    have hpair : (x, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨hx.1.le, hx.2.le⟩, htclosed⟩
    exact hM (mem_image_of_mem (fun p : ℝ × ℝ => ‖kernelDerivative F p.1 p.2‖) hpair)
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel F) (F' := kernelDerivative F) (x₀ := (0 : ℝ))
    (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume) (s := Ioo (-1 : ℝ) 1)
    (bound := fun _ : ℝ => M)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun x => (kernel_continuous hF x).aestronglyMeasurable)
    (kernel_intervalIntegrable hF 0)
    (kernelDerivative_continuous hF 0).aestronglyMeasurable
    hbound (continuous_const.intervalIntegrable 0 1)
    (Eventually.of_forall fun t _ x _ => kernel_hasDerivAt F x t)
  have hvalue : F * (∫ t in (0 : ℝ)..1, kernelDerivative F 0 t) = F / (F + 1) := by
    simpa only [kernelDerivative, kernel, mul_zero, zero_mul, Real.exp_zero, mul_one] using
      normalized_first_moment hF
  have htheta := hdiff.2.const_mul F
  rw [hvalue] at htheta
  exact htheta

theorem theta_deriv_zero {F : ℝ} (hF : 1 < F) : deriv (theta F) 0 = F / (F + 1) :=
  (theta_hasDerivAt_zero hF).deriv

theorem integrated_affine_tangent {F : ℝ} (hF : 1 < F) (x : ℝ) :
    F * (∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 + F * x * (1 - t))) =
      1 + (F / (F + 1)) * x := by
  have hw : IntervalIntegrable (fun t : ℝ => t ^ (F - 1)) volume 0 1 :=
    (weight_continuous hF).intervalIntegrable 0 1
  have hd : IntervalIntegrable (fun t : ℝ => t ^ (F - 1) * (1 - t)) volume 0 1 :=
    ((weight_continuous hF).mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
  have heq : (fun t : ℝ => t ^ (F - 1) * (1 + F * x * (1 - t))) =
      (fun t : ℝ => t ^ (F - 1) + (F * x) * (t ^ (F - 1) * (1 - t))) := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_add hw (hd.const_mul (F * x)),
    intervalIntegral.integral_const_mul, integral_weight hF, integral_weight_distance hF]
  field_simp [ne_of_gt (parameter_pos hF), show F + 1 ≠ 0 by linarith]
  ring

/-- Strict exponential domination at an interior point survives integration. -/
theorem theta_strict_tangent {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    1 + (F / (F + 1)) * x < theta F x := by
  have hlinear : Continuous (fun t : ℝ => t ^ (F - 1) * (1 + F * x * (1 - t))) :=
    (weight_continuous hF).mul
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
  have hcompare := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun t : ℝ => t ^ (F - 1) * (1 + F * x * (1 - t)))
    (g := kernel F x) (a := 0) (b := 1)
    (by norm_num) hlinear.continuousOn (kernel_continuous hF x).continuousOn
    (by
      intro t ht
      have he : 1 + F * x * (1 - t) ≤ Real.exp (F * x * (1 - t)) := by
        linarith [Real.add_one_le_exp (F * x * (1 - t))]
      exact mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht.1.le _))
    (by
      refine ⟨1 / 2, by norm_num, ?_⟩
      have hw : 0 < (1 / 2 : ℝ) ^ (F - 1) := Real.rpow_pos_of_pos (by norm_num) _
      have hz : 0 < F * x * (1 - (1 / 2 : ℝ)) :=
        mul_pos (mul_pos (parameter_pos hF) hx) (by norm_num)
      have he : 1 + F * x * (1 - (1 / 2 : ℝ)) < Real.exp (F * x * (1 - (1 / 2 : ℝ))) := by
        linarith [Real.add_one_lt_exp hz.ne']
      exact mul_lt_mul_of_pos_left he hw)
  have h := mul_lt_mul_of_pos_left hcompare (parameter_pos hF)
  rw [integrated_affine_tangent hF x] at h
  exact h

/-- The kernel is monotone on the entire real premium line, a stronger domain
than the nonnegative half-line used by the edge-ceiling argument. -/
theorem theta_monotone {F : ℝ} (hF : 1 < F) : Monotone (theta F) := by
  intro x y hxy
  apply mul_le_mul_of_nonneg_left _ (parameter_pos hF).le
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (kernel_intervalIntegrable hF x) (kernel_intervalIntegrable hF y)
  intro t ht
  have he : F * x * (1 - t) ≤ F * y * (1 - t) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxy (parameter_pos hF).le) (sub_nonneg.mpr ht.2)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.rpow_nonneg ht.1 _)

theorem theta_monotoneOn {F : ℝ} (hF : 1 < F) : MonotoneOn (theta F) (Ici 0) :=
  (theta_monotone hF).monotoneOn (Ici 0)

/-- The exponential is strictly ordered on an interior set of positive weight. -/
theorem theta_strictMono {F : ℝ} (hF : 1 < F) : StrictMono (theta F) := by
  intro x y hxy
  have hcompare := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := kernel F x) (g := kernel F y) (a := 0) (b := 1) (by norm_num)
    (kernel_continuous hF x).continuousOn (kernel_continuous hF y).continuousOn
    (by
      intro t ht
      have he : F * x * (1 - t) ≤ F * y * (1 - t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxy.le (parameter_pos hF).le) (sub_nonneg.mpr ht.2)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (Real.rpow_nonneg ht.1.le _))
    (by
      refine ⟨1 / 2, by norm_num, ?_⟩
      have he : F * x * (1 - (1 / 2 : ℝ)) < F * y * (1 - (1 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxy (parameter_pos hF)) (by norm_num)
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he)
        (Real.rpow_pos_of_pos (by norm_num : 0 < (1 / 2 : ℝ)) _))
  exact mul_lt_mul_of_pos_left hcompare (parameter_pos hF)

theorem exists_unique_positive_crossing {F eta m : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hm : eta < m) :
    ∃! z : ℝ, 0 < z ∧ theta F z = m / (m - eta) := by
  obtain ⟨z, hz, _, heq⟩ := EdgeCeiling.exists_positive_crossing (theta F) eta
    (F / (F + 1)) m heta (tangent_coefficient_pos hF) hm
    (theta_continuousOn hF) (theta_zero hF) (fun _ hx => theta_strict_tangent hF hx)
  refine ⟨z, ⟨hz, heq⟩, ?_⟩
  intro y hy
  exact (theta_strictMono hF).injective (hy.2.trans heq.symm)

/-- The original analytic sigma integral now receives the verified concrete kernel. -/
theorem sigma_lt {F eta m : ℝ} (hF : 1 < F) (heta : 0 < eta) (hm : eta < m) :
    EdgeCeiling.sigma (theta F) eta m < eta ^ 2 / (2 * (F / (F + 1)) * (m - eta)) := by
  exact EdgeCeiling.sigma_lt (theta F) eta (F / (F + 1)) m
    heta (tangent_coefficient_pos hF) hm (theta_continuousOn hF) (theta_zero hF)
    (theta_monotoneOn hF) (fun _ hx => theta_strict_tangent hF hx)

/-- The universal edge ceiling for weights defined from this actual theta integral.
Identification of those weights with CIR switching costs remains a separate step. -/
theorem edge_lt_ceiling {F eta x y : ℝ} (hF : 1 < F) (heta : 0 < eta)
    (hx : eta ≤ x) (hxy : x < y) :
    (y - x) * EdgeCeiling.sigma (theta F) eta ((x + y) / 2) < eta ^ 2 / (F / (F + 1)) := by
  exact EdgeCeiling.edge_lt_ceiling (theta F) eta (F / (F + 1)) x y
    heta (tangent_coefficient_pos hF) hx hxy (theta_continuousOn hF) (theta_zero hF)
    (theta_monotoneOn hF) (fun _ ht => theta_strict_tangent hF ht)

end Switching.ThetaKernel

end
