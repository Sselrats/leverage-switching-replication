import ItoPort.RationalThetaBounds
import ItoPort.RationalPowerBounds
import Switching.CIRRatio

/-!
# Certified rational bounds for the actual Gamma normalizer

The Gamma integral is split at a positive finite cutoff. Its finite part
is identified with the actual Theta kernel, while the remaining integral
is bounded by the explicitly integrated quadratic exponential tail.
Concrete rational powers and exponential bounds are checked by integer
arithmetic; no external Gamma evaluation is a proof premise.
-/

noncomputable section
namespace ItoPort.RationalGammaNormalization
open Switching MeasureTheory Set Filter
open scoped Topology BigOperators

/-- The literal Euler integrand used by mathlib's real Gamma function. -/
def integrand (F t : ℝ) : ℝ := Real.exp (-t) * t ^ (F - 1)

theorem integrand_integrable {F : ℝ} (hF : 0 < F) :
    IntegrableOn (integrand F) (Ioi 0) volume := Real.GammaIntegral_convergent hF

/-- Exact finite incomplete-Gamma integral, with shape F and rate one. -/
theorem finite_integral_eq_theta {F R : ℝ} (hF : 0 < F) (hR : 0 < R) :
    (∫ t in (0 : ℝ)..R, integrand F t) =
      R ^ F * Real.exp (-R) * ThetaKernel.theta F (R / F) / F := by
  have hchange := intervalIntegral.smul_integral_comp_mul_left (integrand F)
    (a := 0) (b := 1) R
  simp only [smul_eq_mul, mul_zero, mul_one] at hchange
  rw [← hchange]
  have hinner : (∫ t in (0 : ℝ)..1, integrand F (R * t)) =
      R ^ (F - 1) * Real.exp (-R) *
        (∫ t in (0 : ℝ)..1, ThetaKernel.kernel F (R / F) t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : 0 ≤ t := (by simpa using ht : t ∈ Icc (0 : ℝ) 1).1
    have he : -(R * t) = -R + F * (R / F) * (1 - t) := by field_simp [hF.ne']; ring
    unfold integrand ThetaKernel.kernel
    dsimp only
    rw [he, Real.exp_add, Real.mul_rpow hR.le ht0]
    ring
  rw [hinner]
  have hp : R ^ F = R ^ (F - 1) * R := by
    simpa only [sub_add_cancel] using Real.rpow_add_one hR.ne' (F - 1)
  rw [hp, ThetaKernel.theta]
  field_simp [hF.ne']

/-- Exact tail of the quadratic exponential majorant. -/
theorem quadratic_tail_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ t in Ioi R, Real.exp (-t) * t ^ (2 : ℕ)) =
      Real.exp (-R) * (R ^ 2 + 2 * R + 2) := by
  have hd (x : ℝ) : HasDerivAt
      (fun t : ℝ => -(t ^ 2 + 2 * t + 2) * Real.exp (-t))
      (Real.exp (-x) * x ^ 2) x := by
    convert ((((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add_const 2).neg.mul
      ((hasDerivAt_id x).neg.exp)) using 1
    · ext t
      dsimp
    · dsimp
      ring
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (2 : ℕ)) (Ioi R) volume := by
    have hh := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3)).mono_set
      (Ioi_subset_Ioi hR)
    simpa [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] using hh
  have ht : Tendsto (fun t : ℝ => -(t ^ 2 + 2 * t + 2) * Real.exp (-t)) atTop (𝓝 0) := by
    have hh := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)).add
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2)).neg
    convert hh using 1 <;> simp only [pow_one, pow_zero, one_mul, mul_zero, add_zero, neg_zero]
    ext t
    ring
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x (_ : x ∈ Ici R) => hd x) hi ht
  convert hh using 1
  ring

/-- A finite Theta lower/upper enclosure controls the actual Gamma value.
The tail comparison uses F≤3 and a cutoff R≥1, not a numerical Gamma oracle. -/
theorem gamma_bounds_from_theta {F R lo hi : ℝ} (hF : 0 < F) (hF3 : F ≤ 3)
    (hR : 1 ≤ R) (hlo : lo ≤ ThetaKernel.theta F (R / F))
    (hhi : ThetaKernel.theta F (R / F) ≤ hi) :
    R ^ F * Real.exp (-R) * lo / F ≤ Real.Gamma F ∧
      Real.Gamma F ≤ R ^ F * Real.exp (-R) * hi / F +
        Real.exp (-R) * (R ^ 2 + 2 * R + 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have htail := (integrand_integrable hF).mono_set (Ioi_subset_Ioi hR0.le)
  have hsplit := intervalIntegral.integral_interval_add_Ioi (integrand_integrable hF) htail
  rw [finite_integral_eq_theta hF hR0] at hsplit
  have hGamma : (∫ t in Ioi (0 : ℝ), integrand F t) = Real.Gamma F :=
    (Real.Gamma_eq_integral hF).symm
  rw [hGamma] at hsplit
  have htail0 : 0 ≤ ∫ t in Ioi R, integrand F t := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hR0.le.trans ht.le) _)
  have htailU : (∫ t in Ioi R, integrand F t) ≤
      Real.exp (-R) * (R ^ 2 + 2 * R + 2) := by
    rw [← quadratic_tail_integral hR0.le]
    have hi : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (2 : ℕ)) (Ioi R) volume := by
      have hh := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 3)).mono_set
        (Ioi_subset_Ioi hR0.le)
      simpa [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] using hh
    apply integral_mono_ae htail hi
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    apply mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hp := Real.rpow_le_rpow_of_exponent_le (hR.trans ht.le) (show F - 1 ≤ 2 by linarith)
    simpa using hp
  have hc : 0 ≤ R ^ F * Real.exp (-R) / F := by positivity
  constructor
  · have hh := mul_le_mul_of_nonneg_left hlo hc
    simp only [div_mul_eq_mul_div] at hh
    linarith
  · have hh := mul_le_mul_of_nonneg_left hhi hc
    simp only [div_mul_eq_mul_div] at hh
    linarith

private theorem shape_power_bounds :
    (5926682422026123465 / 10 ^ 18 : ℝ) ≤ (124 / 45 : ℝ) ^ ((124 / 45 : ℝ) - 1) ∧
      (124 / 45 : ℝ) ^ ((124 / 45 : ℝ) - 1) ≤ 5926682422026123466 / 10 ^ 18 := by
  convert RationalPowerBounds.rpow_rat_bounds (l := 5926682422026123465 / 10 ^ 18)
    (by norm_num : (0 : ℝ) ≤ 124 / 45)
    79 45 (by norm_num) (by norm_num : (0 : ℝ) ≤ 5926682422026123466 / 10 ^ 18)
    (by norm_num) (by norm_num) using 1 <;> norm_num

private theorem cutoff_power_bounds :
    (42929282691237848477998 / 10 ^ 18 : ℝ) ≤ (48 : ℝ) ^ (124 / 45 : ℝ) ∧
      (48 : ℝ) ^ (124 / 45 : ℝ) ≤ 42929282691237848477999 / 10 ^ 18 := by
  exact RationalPowerBounds.rpow_rat_bounds (l := 42929282691237848477998 / 10 ^ 18)
    (by norm_num : (0 : ℝ) ≤ 48)
    124 45 (by norm_num) (by norm_num : (0 : ℝ) ≤ 42929282691237848477999 / 10 ^ 18)
    (by norm_num) (by norm_num)

private theorem exp_one_bounds :
    (2718281828459045235360287 / 10 ^ 24 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ 2718281828459045235360288 / 10 ^ 24 := by
  have hh := RationalPowerBounds.exp_bounds 30 (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  constructor
  · apply le_trans ?_ hh.1
    norm_num [RationalPowerBounds.expLower, Finset.sum_range_succ]
  · apply le_trans hh.2
    norm_num [RationalPowerBounds.expUpper, RationalPowerBounds.expLower, Finset.sum_range_succ]

private theorem exp_cutoff_bounds :
    (701673591209763173860 : ℝ) ≤ Real.exp 48 ∧
      Real.exp 48 ≤ 701673591209763173880 := by
  have hh := RationalPowerBounds.exp_nat_mul_bounds 48
    (by norm_num : (0 : ℝ) ≤ 2718281828459045235360287 / 10 ^ 24)
    exp_one_bounds.1 exp_one_bounds.2
  simp only [Nat.cast_ofNat, mul_one] at hh
  constructor
  · exact (by norm_num : (701673591209763173860 : ℝ) ≤
        (2718281828459045235360287 / 10 ^ 24) ^ 48).trans hh.1
  · exact hh.2.trans (by norm_num :
        (2718281828459045235360288 / 10 ^ 24 : ℝ) ^ 48 ≤ 701673591209763173880)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem theta_cutoff_bounds :
    (72770022602027596082339 / 10 ^ 6 : ℝ) ≤ ThetaKernel.theta (124 / 45) (48 / (124 / 45)) ∧
      ThetaKernel.theta (124 / 45) (48 / (124 / 45)) ≤ 72770022602027596082341 / 10 ^ 6 := by
  constructor
  · apply le_trans ?_ (RationalThetaBounds.poly_le_theta
      (by norm_num : (1 : ℝ) < 124 / 45) 141 (by norm_num))
    norm_num [RationalThetaBounds.poly, RationalThetaBounds.term, Finset.sum_range_succ,
      ascPochhammer_succ_eval, ascPochhammer_zero]
  · apply le_trans (RationalThetaBounds.theta_le_poly_add
      (by norm_num : (1 : ℝ) < 124 / 45) 141 (by norm_num) (by norm_num))
    norm_num [RationalThetaBounds.poly, RationalThetaBounds.term, Finset.sum_range_succ,
      ascPochhammer_succ_eval, ascPochhammer_zero]

/-- A narrow rational enclosure of the actual Euler Gamma integral at the
paper's nonintegral shape. The entire positive halfline is included. -/
theorem gamma_124_45_bounds :
    (161570414429066908 / 10 ^ 17 : ℝ) ≤ Real.Gamma (124 / 45) ∧
      Real.Gamma (124 / 45) ≤ 161570414429066911 / 10 ^ 17 := by
  have hg := gamma_bounds_from_theta (by norm_num : (0 : ℝ) < 124 / 45)
    (by norm_num) (by norm_num : (1 : ℝ) ≤ 48) theta_cutoff_bounds.1 theta_cutoff_bounds.2
  have he : (1 / 701673591209763173880 : ℝ) ≤ Real.exp (-48) ∧
      Real.exp (-48) ≤ 1 / 701673591209763173860 := by
    rw [Real.exp_neg, ← one_div]
    exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) exp_cutoff_bounds.2,
      one_div_le_one_div_of_le (by norm_num) exp_cutoff_bounds.1⟩
  have hlo : (42929282691237848477998 / 10 ^ 18 : ℝ) *
      (1 / 701673591209763173880) * (72770022602027596082339 / 10 ^ 6) / (124 / 45) ≤
      (48 : ℝ) ^ (124 / 45 : ℝ) * Real.exp (-48) *
        (72770022602027596082339 / 10 ^ 6) / (124 / 45) := by
    gcongr
    · exact cutoff_power_bounds.1
    · exact he.1
  have hhi : (48 : ℝ) ^ (124 / 45 : ℝ) * Real.exp (-48) *
      (72770022602027596082341 / 10 ^ 6) / (124 / 45) + Real.exp (-48) * (48 ^ 2 + 2 * 48 + 2) ≤
      (42929282691237848477999 / 10 ^ 18 : ℝ) *
        (1 / 701673591209763173860) * (72770022602027596082341 / 10 ^ 6) / (124 / 45) +
        (1 / 701673591209763173860) * (48 ^ 2 + 2 * 48 + 2) := by
    gcongr
    · exact cutoff_power_bounds.2
    · exact he.2
    · exact he.2
  constructor
  · calc
      _ ≤ (42929282691237848477998 / 10 ^ 18 : ℝ) *
          (1 / 701673591209763173880) * (72770022602027596082339 / 10 ^ 6) / (124 / 45) := by norm_num
      _ ≤ _ := hlo.trans hg.1
  · calc
      _ ≤ (42929282691237848477999 / 10 ^ 18 : ℝ) *
          (1 / 701673591209763173860) * (72770022602027596082341 / 10 ^ 6) / (124 / 45) +
          (1 / 701673591209763173860) * (48 ^ 2 + 2 * 48 + 2) := hg.2.trans hhi
      _ ≤ _ := by norm_num

/-- The actual CIR flux scale F^(F−1)/Gamma(F), with an enclosure of width
10^-14. No power or Gamma evaluation is supplied as an external premise. -/
theorem normalization_124_45_bounds :
    (366817306433788 / 10 ^ 14 : ℝ) ≤ CIRRatio.gammaNormalization (124 / 45) / (124 / 45) ∧
      CIRRatio.gammaNormalization (124 / 45) / (124 / 45) ≤ 366817306433789 / 10 ^ 14 := by
  have he : CIRRatio.gammaNormalization (124 / 45) / (124 / 45) =
      (124 / 45 : ℝ) ^ ((124 / 45 : ℝ) - 1) / Real.Gamma (124 / 45) := by
    unfold CIRRatio.gammaNormalization
    have hp := Real.rpow_add_one (by norm_num : (124 / 45 : ℝ) ≠ 0) ((124 / 45 : ℝ) - 1)
    simp only [sub_add_cancel] at hp
    rw [hp]
    field_simp
  rw [he]
  have hgpos := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 124 / 45)
  constructor
  · apply (le_div_iff₀ hgpos).mpr
    calc
      _ ≤ (366817306433788 / 10 ^ 14 : ℝ) * (161570414429066911 / 10 ^ 17) :=
        mul_le_mul_of_nonneg_left gamma_124_45_bounds.2 (by norm_num)
      _ ≤ 5926682422026123465 / 10 ^ 18 := by norm_num
      _ ≤ _ := shape_power_bounds.1
  · apply (div_le_iff₀ hgpos).mpr
    calc
      _ ≤ 5926682422026123466 / 10 ^ 18 := shape_power_bounds.2
      _ ≤ (366817306433789 / 10 ^ 14 : ℝ) * (161570414429066908 / 10 ^ 17) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left gamma_124_45_bounds.1 (by norm_num)

/-- Directly usable reciprocal-flux normalization, also with width 10^-14. -/
theorem inverse_normalization_124_45_bounds :
    (27261527263313 / 10 ^ 14 : ℝ) ≤ (CIRRatio.gammaNormalization (124 / 45) / (124 / 45))⁻¹ ∧
      (CIRRatio.gammaNormalization (124 / 45) / (124 / 45))⁻¹ ≤ 27261527263314 / 10 ^ 14 := by
  have hp : 0 < CIRRatio.gammaNormalization (124 / 45) / (124 / 45) :=
    div_pos (CIRRatio.gammaNormalization_pos (by norm_num)) (by norm_num)
  rw [← one_div]
  constructor
  · apply le_trans (by norm_num : (27261527263313 / 10 ^ 14 : ℝ) ≤
      1 / (366817306433789 / 10 ^ 14))
    exact one_div_le_one_div_of_le hp normalization_124_45_bounds.2
  · exact (one_div_le_one_div_of_le (by norm_num) normalization_124_45_bounds.1).trans (by norm_num)

end ItoPort.RationalGammaNormalization
