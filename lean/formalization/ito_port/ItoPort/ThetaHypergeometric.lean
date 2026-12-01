import ItoPort.ThetaAllDerivatives
import Switching.CIRRatio
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The actual Theta series and mathlib hypergeometric identification

The beta moments are evaluated using mathlib's Beta integral. The convergent
power series is proved equal to the existing Theta integral, then identified
with the genuine regularized generalized hypergeometric function. Multiplying
by Gamma(F+1) removes its regularization, giving the standard 1F1 value.
-/

noncomputable section
namespace ItoPort.ThetaHypergeometric
open Switching Set Filter MeasureTheory
open ThetaKernel
open scoped Topology ContDiff BigOperators Nat

/-- The ascending Pochhammer denominator is its actual finite product. -/
theorem pochhammer_eq_prod (F : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval F = ∏ j ∈ Finset.range n, (F + j) := by
  induction n with
  | zero => simp
  | succ n hn => rw [ascPochhammer_succ_eval, hn, Finset.prod_range_succ]

theorem pochhammer_pos {F : ℝ} (hF : 0 < F) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval F := by
  rw [pochhammer_eq_prod]
  exact Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg hF (Nat.cast_nonneg j)

private theorem beta_moment {F : ℝ} (hF : 0 < F) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) =
      (n ! : ℝ) / ∏ j ∈ Finset.range (n + 1), (F + j) := by
  have he : ((∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n : ℝ) : ℂ) =
      Complex.betaIntegral (F : ℂ) (n + 1) := by
    rw [← intervalIntegral.integral_ofReal, Complex.betaIntegral]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ ht).1
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_one, add_sub_cancel_right, Complex.cpow_natCast]
    rw [Complex.ofReal_cpow ht0]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  have hv := Complex.betaIntegral_eval_nat_add_one_right (u := (F : ℂ)) hF n
  rw [← he] at hv
  exact_mod_cast hv

/-- The normalized beta moment is the factorial divided by the Pochhammer
symbol appearing in the manuscript's power series. -/
theorem normalized_beta_moment {F : ℝ} (hF : 0 < F) (n : ℕ) :
    F * (∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) =
      (n ! : ℝ) / (ascPochhammer ℝ n).eval (F + 1) := by
  have hprod : (∏ j ∈ Finset.range (n + 1), (F + j)) =
      F * (ascPochhammer ℝ n).eval (F + 1) := by
    rw [Finset.prod_range_succ', pochhammer_eq_prod]
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [beta_moment hF n, hprod]
  field_simp [hF.ne', (pochhammer_pos (by linarith : 0 < F + 1) n).ne']

private theorem real_exp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

/-- The actual exponential integral has the stated convergent Pochhammer
series for every real state, not just nonnegative states. -/
theorem theta_hasSum {F : ℝ} (hF : 1 < F) (x : ℝ) :
    HasSum (fun n : ℕ => (F * x) ^ n / (ascPochhammer ℝ n).eval (F + 1))
      (theta F x) := by
  let f : ℕ → ℝ → ℝ := fun n t =>
    t ^ (F - 1) * ((F * x * (1 - t)) ^ n / (n ! : ℝ))
  have hfc (n : ℕ) : Continuous (f n) := by
    dsimp [f]
    apply (weight_continuous hF).mul
    fun_prop
  have hnorm (n : ℕ) (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖f n t‖ ≤ |F * x| ^ n / (n ! : ℝ) := by
    have ht' : t ∈ Ioc (0 : ℝ) 1 := by
      simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
    have hw0 : 0 ≤ t ^ (F - 1) := Real.rpow_nonneg ht'.1.le _
    have hw1 : t ^ (F - 1) ≤ 1 := Real.rpow_le_one ht'.1.le ht'.2 (by linarith)
    have htp : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
    have he : |F * x * (1 - t)| ≤ |F * x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) htp
    dsimp [f]
    rw [abs_mul, abs_div, abs_pow, abs_of_nonneg hw0,
      abs_of_nonneg (Nat.cast_nonneg (n !) : (0 : ℝ) ≤ (n ! : ℝ))]
    calc
      t ^ (F - 1) * (|F * x * (1 - t)| ^ n / (n ! : ℝ)) ≤
          1 * (|F * x| ^ n / (n ! : ℝ)) :=
        mul_le_mul hw1 (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) he n) (Nat.cast_nonneg _))
          (by positivity) (by norm_num)
      _ = _ := one_mul _
  have hs (t : ℝ) : HasSum (fun n => f n t) (kernel F x t) :=
    (real_exp_hasSum (F * x * (1 - t))).mul_left (t ^ (F - 1))
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := f) (f := kernel F x) (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := volume)
    (fun n _ => |F * x| ^ n / (n ! : ℝ))
    (fun n => (hfc n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun t ht => hnorm n t ht)
    (Eventually.of_forall fun _ _ => (real_exp_hasSum |F * x|).summable)
    (continuous_const.intervalIntegrable 0 1)
    (Eventually.of_forall fun t _ => hs t)
  have hm := hint.mul_left F
  change HasSum _ (theta F x) at hm
  apply hm.congr_fun
  intro n
  symm
  have hfactor : (fun t => f n t) = fun t =>
      ((F * x) ^ n / (n ! : ℝ)) * (t ^ (F - 1) * (1 - t) ^ n) := by
    funext t
    dsimp [f]
    rw [mul_pow]
    ring
  rw [hfactor, intervalIntegral.integral_const_mul]
  have hb := normalized_beta_moment (parameter_pos hF) n
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  calc
    F * ((F * x) ^ n / (n ! : ℝ) *
        ∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) =
      ((F * x) ^ n / (n ! : ℝ)) *
        (F * ∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) := by ring
    _ = _ := by rw [hb]; field_simp

theorem theta_eq_tsum {F : ℝ} (hF : 1 < F) (x : ℝ) :
    theta F x = ∑' n : ℕ, (F * x) ^ n / (ascPochhammer ℝ n).eval (F + 1) :=
  (theta_hasSum hF x).tsum_eq.symm

private theorem pochhammer_ofReal (F : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval F : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (F : ℂ) := by
  rw [ascPochhammer_eval₂ Complex.ofRealHom]
  exact (Polynomial.eval₂_at_apply (p := ascPochhammer ℝ n) Complex.ofRealHom F).symm

/-- Removing the regularization of mathlib's genuine 1F1 coefficients. -/
theorem regularized_coefficient {F : ℝ} (hF : 0 < F) (n : ℕ) :
    Complex.Gamma (F : ℂ) * Complex.regularizedHGFunCoeff {1} {(F : ℂ)} n =
      ((ascPochhammer ℂ n).eval (F : ℂ))⁻¹ := by
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hG : Complex.Gamma (F : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hF
  have hGn : Complex.Gamma ((F : ℂ) + n) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using add_pos_of_pos_of_nonneg hF (Nat.cast_nonneg n))
  have hnot : ∀ k : ℕ, (F : ℂ) ≠ -k := by
    intro k hk
    have hr := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [Complex.regularizedHGFunCoeff]
  simp only [Multiset.map_singleton, Multiset.prod_singleton, ascPochhammer_eval_one]
  rw [← Complex.Gamma_add_nat_div_Gamma_eq (F : ℂ) hnot]
  field_simp

/-- Literal identification with mathlib's regularized generalized
hypergeometric function, with its Gamma normalization explicitly restored.
The singleton numerator `{1}` and denominator `{F+1}` are precisely 1F1. -/
theorem theta_eq_gamma_mul_regularizedHGFun {F : ℝ} (hF : 1 < F) (x : ℝ) :
    (theta F x : ℂ) = Complex.Gamma ((F + 1 : ℝ) : ℂ) *
      Complex.regularizedHGFun {1} {((F + 1 : ℝ) : ℂ)} ((F * x : ℝ) : ℂ) := by
  rw [theta_eq_tsum hF x, Complex.ofReal_tsum]
  unfold Complex.regularizedHGFun Complex.regularizedHGFunSeries
  change _ = Complex.Gamma ((F + 1 : ℝ) : ℂ) *
    FormalMultilinearSeries.ofScalarsSum
      (Complex.regularizedHGFunCoeff {1} {((F + 1 : ℝ) : ℂ)}) ((F * x : ℝ) : ℂ)
  rw [FormalMultilinearSeries.ofScalars_sum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [smul_eq_mul, ← mul_assoc, regularized_coefficient (by linarith : 0 < F + 1)]
  push_cast
  rw [pochhammer_ofReal]
  push_cast
  ring

/-- The library confluent series has infinite radius; the Gamma multiplier
in the preceding theorem changes its normalization, not its domain. -/
theorem hypergeometric_radius (F : ℝ) :
    (Complex.regularizedHGFunSeries {1} {((F + 1 : ℝ) : ℂ)}).radius = ⊤ :=
  Complex.radius_regularizedHGFunSeries_eq_top (by simp)

/-- Every Taylor coefficient at the origin is evaluated explicitly. -/
theorem iteratedDeriv_zero {F : ℝ} (hF : 1 < F) (n : ℕ) :
    iteratedDeriv n (theta F) 0 =
      (n ! : ℝ) * F ^ n / (ascPochhammer ℝ n).eval (F + 1) := by
  rw [ThetaAllDerivatives.iteratedDeriv_eq_integral hF]
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, mul_pow]
  have he : (fun t : ℝ => t ^ (F - 1) * (F ^ n * (1 - t) ^ n)) =
      fun t => F ^ n * (t ^ (F - 1) * (1 - t) ^ n) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul]
  calc
    F * (F ^ n * ∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) =
      F ^ n * (F * ∫ t in (0 : ℝ)..1, t ^ (F - 1) * (1 - t) ^ n) := by ring
    _ = _ := by rw [normalized_beta_moment (parameter_pos hF) n]; ring

/-- The actual normalized Gamma cumulative/flux ratio has this convergent
series at every positive state. -/
theorem gamma_ratio_hasSum {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    HasSum (fun n : ℕ => (F * x) ^ n / (ascPochhammer ℝ n).eval (F + 1))
      (CIRRatio.cumulative (CIRRatio.gammaNormalization F) F x /
        CIRRatio.flux (CIRRatio.gammaNormalization F) F x) := by
  rw [CIRRatio.gamma_cumulative_div_flux hF hx]
  exact theta_hasSum hF x

/-- The special-function identity is for the actual Gamma ratio, with the
library's regularization factor stated explicitly. -/
theorem gamma_ratio_eq_hypergeometric {F x : ℝ} (hF : 1 < F) (hx : 0 < x) :
    ((CIRRatio.cumulative (CIRRatio.gammaNormalization F) F x /
        CIRRatio.flux (CIRRatio.gammaNormalization F) F x : ℝ) : ℂ) =
      Complex.Gamma ((F + 1 : ℝ) : ℂ) *
        Complex.regularizedHGFun {1} {((F + 1 : ℝ) : ℂ)} ((F * x : ℝ) : ℂ) := by
  rw [CIRRatio.gamma_cumulative_div_flux hF hx]
  exact theta_eq_gamma_mul_regularizedHGFun hF x

end ItoPort.ThetaHypergeometric
