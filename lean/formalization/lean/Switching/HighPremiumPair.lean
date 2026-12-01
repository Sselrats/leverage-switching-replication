import Switching.GammaTailRatio

/-!
# Finiteness of the actual Gamma pair area

For nonnegative labels `i < j`, the Gamma-normalized positive-part area is
finite exactly when the premium is below their midpoint. At and above that
midpoint its integrand tends to the strictly positive constant
`(j-i)*(i+j)/2`, so the Lebesgue integral is infinite.

The infinite area is expressed using an `ENNReal` integral and failure of
`IntegrableOn`. The existing real-valued `PairCost.gammaCost` uses Lean's
totalized Bochner integral; it represents the area only in the integrable
regime. No stochastic optimality or critical-control-cost identification is
asserted here.
-/

noncomputable section
namespace Switching.HighPremiumPair

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The original positive-part quotient with the actual Gamma normalization. -/
def gammaIntegrand (F eta i j x : ℝ) : ℝ :=
  PairCost.integrand (CIRRatio.gammaNormalization F) F eta i j x

/-- Extended nonnegative pair area, including infinite values. -/
def extendedGammaCost (F eta i j : ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ x in Ioi 0, ENNReal.ofReal (gammaIntegrand F eta i j x)

theorem gammaIntegrand_nonneg {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta i j : ℝ) : 0 ≤ gammaIntegrand F eta i j x :=
  div_nonneg (le_max_right _ _) (GreenPoisson.flux_pos hF hx).le

theorem gammaIntegrand_nonneg_ae {F : ℝ} (hF : 1 < F) (eta i j : ℝ) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] gammaIntegrand F eta i j := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact gammaIntegrand_nonneg hF hx eta i j

/-- In the high-premium regime the better constant label is `j`. The
remaining quotient is exactly the tail-to-flux ratio, not `P/q`. -/
theorem gammaIntegrand_eq_tail {F eta i j x : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hx : 0 < x) :
    gammaIntegrand F eta i j x = (j - i) *
      max ((i + j) / 2 - (eta - (i + j) / 2) * GreenPoisson.downwardDensity F x) 0 := by
  have hq := GreenPoisson.flux_pos hF hx
  have hB : max (PairCost.meanReward eta i) (PairCost.meanReward eta j) =
      PairCost.meanReward eta j := by
    apply max_eq_right
    have h := mul_nonneg (sub_nonneg.mpr hij.le) (sub_nonneg.mpr hm)
    rw [← PairCost.meanReward_sub] at h
    linarith
  have hr : (PairCost.pairCurve (CIRRatio.gammaNormalization F) F eta i j x -
      PairCost.meanReward eta j) / GreenPoisson.flux F x =
      (j - i) * ((i + j) / 2 - (eta - (i + j) / 2) * GreenPoisson.downwardDensity F x) := by
    unfold PairCost.pairCurve PairCost.meanReward GreenPoisson.downwardDensity
    change (_ + (j - i) * ((eta - (i + j) / 2) * GreenPoisson.cumulative F x +
      (i + j) / 2 * GreenPoisson.flux F x) - _) / GreenPoisson.flux F x = _
    field_simp
    ring
  unfold gammaIntegrand PairCost.integrand
  rw [hB]
  change max (_ - _) 0 / GreenPoisson.flux F x = _
  rw [← max_div_div_right hq.le, zero_div, hr,
    mul_max_of_nonneg _ _ (sub_nonneg.mpr hij.le), mul_zero]

/-- At equality the positive-part quotient is constant on the whole positive
half-line. The midpoint hypothesis supplies positivity of this constant. -/
theorem gammaIntegrand_at_midpoint {F i j x : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : 0 ≤ (i + j) / 2) (hx : 0 < x) :
    gammaIntegrand F ((i + j) / 2) i j x = (j - i) * ((i + j) / 2) := by
  rw [gammaIntegrand_eq_tail hF hij le_rfl hx]
  simp only [sub_self, zero_mul, sub_zero, max_eq_left hm]

theorem gammaIntegrand_tendsto {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 ≤ (i + j) / 2) :
    Tendsto (gammaIntegrand F eta i j) atTop (𝓝 ((j - i) * ((i + j) / 2))) := by
  have hlim : Tendsto (fun x : ℝ => (j - i) *
      max ((i + j) / 2 - (eta - (i + j) / 2) * GreenPoisson.downwardDensity F x) 0)
      atTop (𝓝 ((j - i) * ((i + j) / 2))) := by
    have ht := (tendsto_const_nhds (x := j - i)).mul
      (((tendsto_const_nhds (x := (i + j) / 2)).sub
        ((tendsto_const_nhds (x := eta - (i + j) / 2)).mul
          (GammaTailRatio.downwardDensity_tendsto_zero hF))).max
            (tendsto_const_nhds (x := (0 : ℝ))))
    simpa only [mul_zero, sub_zero, max_eq_left hmid] using ht
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (gammaIntegrand_eq_tail hF hij hm hx).symm

theorem gammaIntegrand_eventually_pos_lower {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 < (i + j) / 2) :
    ∀ᶠ x in atTop, (j - i) * ((i + j) / 2) / 2 ≤ gammaIntegrand F eta i j x := by
  apply (gammaIntegrand_tendsto hF hij hm hmid.le).eventually_const_le
  have hp := mul_pos (sub_pos.mpr hij) hmid
  linarith

private theorem lintegral_Ioi_eq_top_of_eventually_lower {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hbound : ∀ᶠ x in atTop, c ≤ f x) :
    (∫⁻ x in Ioi 0, ENNReal.ofReal (f x)) = ∞ := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 hbound
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  apply top_le_iff.mp
  calc
    ∞ = ∫⁻ _ in Ioi (max 0 a), ENNReal.ofReal c := by
      rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hc0]
    _ ≤ ∫⁻ x in Ioi (max 0 a), ENNReal.ofReal (f x) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro x hx
      exact ENNReal.ofReal_le_ofReal (ha x ((le_max_right 0 a).trans hx.le))
    _ ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal (f x) := by
      apply lintegral_mono' (Measure.restrict_mono _ le_rfl) le_rfl
      intro x hx
      exact (le_max_left 0 a).trans_lt hx

/-- The actual nonnegative area diverges at and above the midpoint. -/
theorem lintegral_gammaIntegrand_eq_top {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 < (i + j) / 2) :
    (∫⁻ x in Ioi 0, ENNReal.ofReal (gammaIntegrand F eta i j x)) = ∞ :=
  lintegral_Ioi_eq_top_of_eventually_lower
    (div_pos (mul_pos (sub_pos.mpr hij) hmid) (by norm_num))
    (gammaIntegrand_eventually_pos_lower hF hij hm hmid)

theorem gammaIntegrand_not_integrable {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 < (i + j) / 2) :
    ¬ IntegrableOn (gammaIntegrand F eta i j) (Ioi 0) := by
  intro hi
  have hfinite := (hasFiniteIntegral_iff_ofReal
    (gammaIntegrand_nonneg_ae hF eta i j)).mp hi.hasFiniteIntegral
  rw [lintegral_gammaIntegrand_eq_top hF hij hm hmid] at hfinite
  exact lt_irrefl _ hfinite

theorem extendedGammaCost_eq_top {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 < (i + j) / 2) :
    extendedGammaCost F eta i j = ∞ := by
  rw [extendedGammaCost, lintegral_gammaIntegrand_eq_top hF hij hm hmid]
  norm_num

theorem gammaIntegrand_integrable_iff {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    IntegrableOn (gammaIntegrand F eta i j) (Ioi 0) ↔ eta < (i + j) / 2 := by
  constructor
  · intro hint
    by_contra hm
    exact gammaIntegrand_not_integrable hF hij (le_of_not_gt hm) (by linarith) hint
  · intro hm
    exact PairCost.integrand_integrable
      (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF)) hF heta hij hm

/-- In the integrable regime the extended area agrees with the existing
real-valued formula, including its factor of one half. -/
theorem extendedGammaCost_eq_ofReal {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hij : i < j) (hm : eta < (i + j) / 2) :
    extendedGammaCost F eta i j = ENNReal.ofReal (PairCost.gammaCost F eta i j) := by
  have hint : IntegrableOn (gammaIntegrand F eta i j) (Ioi 0) :=
    PairCost.integrand_integrable
      (CIRRatio.gammaNormalization_pos (ThetaKernel.parameter_pos hF)) hF heta hij hm
  rw [extendedGammaCost, ← ofReal_integral_eq_lintegral_ofReal hint
    (gammaIntegrand_nonneg_ae hF eta i j)]
  unfold PairCost.gammaCost PairCost.cost
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [gammaIntegrand, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

theorem extendedGammaCost_lt_top_iff {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    extendedGammaCost F eta i j < ∞ ↔ eta < (i + j) / 2 := by
  constructor
  · intro hfinite
    by_contra hm
    rw [extendedGammaCost_eq_top hF hij (le_of_not_gt hm) (by linarith)] at hfinite
    exact lt_irrefl _ hfinite
  · intro hm
    rw [extendedGammaCost_eq_ofReal hF heta hij hm]
    exact ENNReal.ofReal_lt_top

theorem extendedGammaCost_eq_top_iff {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    extendedGammaCost F eta i j = ∞ ↔ (i + j) / 2 ≤ eta := by
  rw [← not_lt_top_iff, extendedGammaCost_lt_top_iff hF heta hi hij, not_lt]

/-- This is a statement about Lean's totalization convention, not a zero
critical cost: the actual extended area in this regime is infinite. -/
theorem totalized_gammaCost_eq_zero {F eta i j : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : (i + j) / 2 ≤ eta) (hmid : 0 < (i + j) / 2) :
    PairCost.gammaCost F eta i j = 0 := by
  have h := gammaIntegrand_not_integrable hF hij hm hmid
  change ¬ IntegrableOn (PairCost.integrand (CIRRatio.gammaNormalization F) F eta i j) (Ioi 0) at h
  rw [PairCost.gammaCost, PairCost.cost, integral_undef h, mul_zero]

end Switching.HighPremiumPair
end
