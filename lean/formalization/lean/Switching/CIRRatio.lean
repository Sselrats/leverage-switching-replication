import Switching.ThetaKernel
import Switching.SigmaGeometry
import Switching.SigmaAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Identification of the explicit density ratio with the Theta integral

For `density(C,F,x) = C*x^(F-1)*exp(-F*x)`, define `P` by the actual
integral from zero to x and `q = x*density/F`. A change of variable proves
`P/q = ThetaKernel.theta F` for positive x and nonzero C. The Gamma
normalization in v5.5 is then a direct specialization.

This is an identity between explicit real functions. It does not prove
that the density is the invariant law of a CIR stochastic process, nor
the stochastic-control pair-cost representation.
-/

noncomputable section

namespace Switching.CIRRatio

open MeasureTheory Set
open Filter
open scoped Topology

def density (C F x : ℝ) : ℝ := C * x ^ (F - 1) * Real.exp (-F * x)

def cumulative (C F x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, density C F y

def flux (C F x : ℝ) : ℝ := x * density C F x / F

theorem density_continuous {F : ℝ} (hF : 1 < F) (C : ℝ) :
    Continuous (density C F) :=
  (continuous_const.mul (ThetaKernel.weight_continuous hF)).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- In the manuscript regime these are genuine finite-interval integrals,
not just equalities between Lean's totalized integral expressions. -/
theorem density_intervalIntegrable {F : ℝ} (hF : 1 < F) (C a b : ℝ) :
    IntervalIntegrable (density C F) volume a b :=
  (density_continuous hF C).intervalIntegrable a b

theorem density_rescale (C F x t : ℝ) (hx : 0 < x) (ht : 0 ≤ t) :
    density C F (x * t) = density C F x * ThetaKernel.kernel F x t := by
  have he : Real.exp (-F * (x * t)) =
      Real.exp (-F * x) * Real.exp (F * x * (1 - t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold density ThetaKernel.kernel
  rw [Real.mul_rpow hx.le ht, he]
  ring

theorem cumulative_rescale (C F x : ℝ) (hx : 0 < x) :
    cumulative C F x =
      x * density C F x * (∫ t in (0 : ℝ)..1, ThetaKernel.kernel F x t) := by
  have hchange : x * (∫ t in (0 : ℝ)..1, density C F (x * t)) =
      cumulative C F x := by
    have h := intervalIntegral.smul_integral_comp_mul_left (density C F) (a := 0) (b := 1) x
    simp only [smul_eq_mul, mul_zero, mul_one] at h
    exact h
  rw [← hchange]
  have hinner : (∫ t in (0 : ℝ)..1, density C F (x * t)) =
      density C F x * (∫ t in (0 : ℝ)..1, ThetaKernel.kernel F x t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (by simpa using ht : t ∈ Icc (0 : ℝ) 1).1
    exact density_rescale C F x t hx ht0
  rw [hinner]
  ring

theorem density_ne_zero {C F x : ℝ} (hC : C ≠ 0) (hx : 0 < x) :
    density C F x ≠ 0 := by
  unfold density
  exact mul_ne_zero (mul_ne_zero hC (Real.rpow_pos_of_pos hx _).ne') (Real.exp_ne_zero _)

theorem cumulative_div_flux (C F x : ℝ) (hC : C ≠ 0) (hF : F ≠ 0)
    (hx : 0 < x) : cumulative C F x / flux C F x = ThetaKernel.theta F x := by
  rw [cumulative_rescale C F x hx]
  unfold flux ThetaKernel.theta
  field_simp [hx.ne', density_ne_zero hC hx, hF]

/-- The normalization appearing in the paper's explicit density formula. -/
def gammaNormalization (F : ℝ) : ℝ := F ^ F / Real.Gamma F

theorem gammaNormalization_pos {F : ℝ} (hF : 0 < F) : 0 < gammaNormalization F :=
  div_pos (Real.rpow_pos_of_pos hF F) (Real.Gamma_pos_of_pos hF)

theorem gamma_cumulative_div_flux {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    cumulative (gammaNormalization F) F x / flux (gammaNormalization F) F x =
      ThetaKernel.theta F x := by
  have hFpos := ThetaKernel.parameter_pos hF
  exact cumulative_div_flux _ F x (gammaNormalization_pos hFpos).ne' hFpos.ne' hx

/-- The paper's density ratio therefore has the strict tangent bound. -/
theorem gamma_ratio_strict_tangent {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    1 + (F / (F + 1)) * x <
      cumulative (gammaNormalization F) F x / flux (gammaNormalization F) F x := by
  rw [gamma_cumulative_div_flux hF hx]
  exact ThetaKernel.theta_strict_tangent hF hx

/-- `P/q` is extended by its limiting value at zero, where the raw quotient
would be `0/0` in Lean. Statements on the half-line use this extension. -/
def extendedRatio (C F x : ℝ) : ℝ := if x = 0 then 1 else cumulative C F x / flux C F x

theorem extendedRatio_eq_theta {C F x : ℝ} (hC : C ≠ 0) (hF : 1 < F) (hx : 0 ≤ x) :
    extendedRatio C F x = ThetaKernel.theta F x := by
  by_cases hx0 : x = 0
  · subst x
    simp [extendedRatio, ThetaKernel.theta_zero hF]
  · rw [extendedRatio, ite_eq_right hx0]
    exact cumulative_div_flux C F x hC (ThetaKernel.parameter_pos hF).ne'
      (lt_of_le_of_ne hx (Ne.symm hx0))

theorem extendedRatio_continuousOn {C F : ℝ} (hC : C ≠ 0) (hF : 1 < F) :
    ContinuousOn (extendedRatio C F) (Ici 0) :=
  (ThetaKernel.theta_continuousOn hF).congr (fun _ hx => extendedRatio_eq_theta hC hF hx)

theorem sigma_extendedRatio_eq {C F : ℝ} (hC : C ≠ 0) (hF : 1 < F) (eta m : ℝ) :
    EdgeCeiling.sigma (extendedRatio C F) eta m =
      EdgeCeiling.sigma (ThetaKernel.theta F) eta m := by
  unfold EdgeCeiling.sigma
  apply setIntegral_congr_fun measurableSet_Ici
  intro x hx
  unfold EdgeCeiling.positiveResidual EdgeCeiling.residual
  rw [extendedRatio_eq_theta hC hF hx]

/-- The actual extended density ratio inherits the integral ceiling. -/
theorem gamma_ratio_sigma_lt {F eta m : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hm : eta < m) :
    EdgeCeiling.sigma (extendedRatio (gammaNormalization F) F) eta m <
      eta ^ 2 / (2 * (F / (F + 1)) * (m - eta)) := by
  rw [sigma_extendedRatio_eq (gammaNormalization_pos (ThetaKernel.parameter_pos hF)).ne' hF]
  exact EdgeCeiling.sigma_lt (ThetaKernel.theta F) eta (F / (F + 1)) m heta
    (ThetaKernel.tangent_coefficient_pos hF) hm (ThetaKernel.theta_continuousOn hF)
    (ThetaKernel.theta_zero hF) ((ThetaKernel.theta_monotone hF).monotoneOn _)
    (fun _ hx => ThetaKernel.theta_strict_tangent hF hx)

/-- Sigma formed from the paper's explicit Gamma-density ratio, extended at zero. -/
def sigma (F eta m : ℝ) : ℝ :=
  EdgeCeiling.sigma (extendedRatio (gammaNormalization F) F) eta m

theorem sigma_eq_theta {F : ℝ} (hF : 1 < F) (eta : ℝ) :
    sigma F eta = EdgeCeiling.sigma (ThetaKernel.theta F) eta := by
  funext m
  exact sigma_extendedRatio_eq (gammaNormalization_pos (ThetaKernel.parameter_pos hF)).ne' hF eta m

/-- All sigma shape, ceiling, and asymptotic claims in Proposition `prop:ceiling`
for the explicitly defined density functions, with no abstract Theta premises. -/
theorem sigma_properties {F eta : ℝ} (hF : 1 < F) (heta : 0 < eta) :
    StrictAntiOn (sigma F eta) (Ioi eta) ∧
    StrictConvexOn ℝ (Ioi eta) (sigma F eta) ∧
    (∀ m, eta < m → sigma F eta m < eta ^ 2 / (2 * (F / (F + 1)) * (m - eta))) ∧
    Tendsto (fun m : ℝ => 2 * (m - eta) * sigma F eta m) atTop
      (𝓝 (eta ^ 2 / (F / (F + 1)))) := by
  rw [sigma_eq_theta hF eta]
  have hk := ThetaKernel.tangent_coefficient_pos hF
  have hc := ThetaKernel.theta_continuousOn hF
  have hz := ThetaKernel.theta_zero hF
  have hm := ThetaKernel.theta_monotoneOn hF
  have ht : ∀ x : ℝ, 0 < x → 1 + (F / (F + 1)) * x < ThetaKernel.theta F x :=
    fun _ hx => ThetaKernel.theta_strict_tangent hF hx
  refine ⟨SigmaGeometry.sigma_strictAntiOn _ eta _ heta hk hc hz hm ht,
    SigmaGeometry.sigma_strictConvexOn _ eta _ heta hk hc hz hm ht, ?_, ?_⟩
  · intro m hmeta
    exact EdgeCeiling.sigma_lt _ eta _ m heta hk hmeta hc hz hm ht
  · exact SigmaAsymptotics.scaled_sigma_tendsto _ eta _ heta hk hc hz hm ht
      (ThetaKernel.theta_hasDerivAt_zero hF).hasDerivWithinAt

theorem ceiling_eq_paperW {F : ℝ} (hF : 1 < F) (eta : ℝ) :
    eta ^ 2 / (F / (F + 1)) = (1 + 1 / F) * eta ^ 2 := by
  field_simp [(ThetaKernel.parameter_pos hF).ne', show F + 1 ≠ 0 by linarith]

end Switching.CIRRatio
