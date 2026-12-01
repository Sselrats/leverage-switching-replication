import Switching.CycleNumerator
import Switching.SigmaQuadrature
import Switching.ThetaTaylor

/-!
# A fixed positive three-level cycle expression

The entry and two candidate turning states are exact rational numbers from
the manuscript's three-level example. Finite Taylor estimates of the actual
Theta integral prove that the explicit cycle numerator exceeds `0.08`.
The candidates are never assumed to be exact crossings. The reciprocal
flux integral is positive and integrable, so the explicit ratio is positive.

No regenerative-cycle reward identity or stochastic CIR gain is asserted.
-/

noncomputable section

namespace Switching.ThreeLevelCycle

open Set MeasureTheory
open scoped BigOperators

def entry : ℝ := 1 / 10000
def firstTop : ℝ := 3455291 / 1000000
def secondTop : ℝ := 497477 / 500000

def left : Fin 2 → ℝ := ![1, 3 / 2]
def right : Fin 2 → ℝ := ![3 / 2, 3]
def top : Fin 2 → ℝ := ![firstTop, secondTop]

def cycleNumerator : ℝ :=
  CycleNumerator.numerator 2 (61 / 50) (89 / 100) left right top entry

def cycleDuration : ℝ := CycleNumerator.duration 2 entry firstTop

theorem state_order : 0 < entry ∧ entry < secondTop ∧ secondTop < firstTop := by
  norm_num [entry, firstTop, secondTop]

theorem edge_order : ∀ i : Fin 2, left i < right i := by
  intro i
  fin_cases i <;> norm_num [left, right]

/-- The part lost by moving the entry away from zero is at most `eta*entry`.
This is integrated from `Theta(x) ≥ Theta(0)=1`, not an assumed area estimate. -/
theorem residual_entry_area_le {F eta m e : ℝ} (hF : 1 < F) (hm : eta < m)
    (he : 0 ≤ e) :
    EdgeCeiling.truncatedSigma (ThetaKernel.theta F) eta m e ≤ eta * e := by
  have hc : Continuous (EdgeCeiling.residual (ThetaKernel.theta F) eta m) :=
    continuous_const.sub (continuous_const.mul (ThetaKernel.theta_continuous hF))
  have hbound := intervalIntegral.integral_mono_on (μ := volume) he (hc.intervalIntegrable 0 e)
    (continuous_const.intervalIntegrable 0 e) (g := fun _ : ℝ => eta) (fun x hx => by
      have ht := ThetaKernel.theta_monotone hF hx.1
      rw [ThetaKernel.theta_zero hF] at ht
      unfold EdgeCeiling.residual
      nlinarith [mul_le_mul_of_nonneg_left ht (sub_pos.mpr hm).le])
  simpa only [EdgeCeiling.truncatedSigma, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm] using hbound

/-- A finite Theta-integral upper certificate gives an actual pair-area lower bound
at an arbitrary candidate top, without any crossing equality. -/
theorem pair_area_lower {F eta i j e t I_upper : ℝ} (hF : 1 < F)
    (hij : i < j) (hm : eta < (i + j) / 2) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hI : (∫ x in 0..t, ThetaKernel.theta F x) ≤ I_upper) :
    (j - i) * (((i + j) / 2) * t - ((i + j) / 2 - eta) * I_upper - eta * e) ≤
      ∫ x in e..t, CycleNumerator.pairResidual F eta i j x := by
  have hc : Continuous (EdgeCeiling.residual (ThetaKernel.theta F) eta ((i + j) / 2)) :=
    continuous_const.sub (continuous_const.mul (ThetaKernel.theta_continuous hF))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) e) (hc.intervalIntegrable e t)
  have hentry := residual_entry_area_le hF hm he
  have htop := SigmaQuadrature.truncatedSigma_eq_integral
    (eta := eta) (m := (i + j) / 2) ht (ThetaKernel.theta_continuousOn hF)
  have hbound : ((i + j) / 2) * t - ((i + j) / 2 - eta) * I_upper - eta * e ≤
      ∫ x in e..t, EdgeCeiling.residual (ThetaKernel.theta F) eta ((i + j) / 2) x := by
    unfold EdgeCeiling.truncatedSigma at hentry htop
    nlinarith [mul_le_mul_of_nonneg_left hI (sub_pos.mpr hm).le]
  unfold CycleNumerator.pairResidual
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hbound (sub_pos.mpr hij).le

/-- A rational certificate for the first candidate's actual Theta integral. -/
theorem first_theta_integral_upper :
    (∫ x in (0 : ℝ)..firstTop, ThetaKernel.theta 2 x) ≤ 631 / 20 := by
  apply (ThetaTaylor.integral_theta_le_primitive_add 13
    (by norm_num [firstTop]) (by norm_num [firstTop])).trans
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial, firstTop]

/-- The second candidate requires only six Taylor terms. -/
theorem second_theta_integral_upper :
    (∫ x in (0 : ℝ)..secondTop, ThetaKernel.theta 2 x) ≤ 37 / 25 := by
  apply (ThetaTaylor.integral_theta_le_primitive_add 6
    (by norm_num [secondTop]) (by norm_num [secondTop])).trans
  norm_num [ThetaPolynomial.primitive, ThetaPolynomial.primitiveTerm,
    Finset.sum_range_succ, Nat.factorial, secondTop]

theorem first_pair_area_lower : (1686 / 1000 : ℝ) <
    ∫ x in entry..firstTop, CycleNumerator.pairResidual 2 (61 / 50) 1 (3 / 2) x := by
  have h := pair_area_lower (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (61 / 50 : ℝ) < (1 + 3 / 2) / 2)
    (by norm_num [entry] : 0 ≤ entry) (by norm_num [firstTop] : 0 ≤ firstTop)
    first_theta_integral_upper
  norm_num [entry, firstTop] at h ⊢
  linarith

theorem second_pair_area_lower : (1071 / 1000 : ℝ) <
    ∫ x in entry..secondTop, CycleNumerator.pairResidual 2 (61 / 50) (3 / 2) 3 x := by
  have h := pair_area_lower (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (3 / 2 : ℝ) < 3) (by norm_num : (61 / 50 : ℝ) < (3 / 2 + 3) / 2)
    (by norm_num [entry] : 0 ≤ entry) (by norm_num [secondTop] : 0 ≤ secondTop)
    second_theta_integral_upper
  norm_num [entry, secondTop] at h ⊢
  linarith

/-- The fixed actual-integral numerator has a certified margin above zero. -/
theorem numerator_gt : (2 / 25 : ℝ) < cycleNumerator := by
  unfold cycleNumerator CycleNumerator.numerator
  simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat, left, right, top,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [first_pair_area_lower, second_pair_area_lower]

theorem numerator_pos : 0 < cycleNumerator := lt_trans (by norm_num) numerator_gt

theorem duration_integrable :
    IntervalIntegrable (fun x => (CIRRatio.flux (CIRRatio.gammaNormalization 2) 2 x)⁻¹)
      volume entry firstTop :=
  CycleNumerator.reciprocal_flux_intervalIntegrable (by norm_num) state_order.1
    (state_order.2.1.trans state_order.2.2).le

theorem duration_pos : 0 < cycleDuration :=
  CycleNumerator.duration_pos (by norm_num) state_order.1
    (state_order.2.1.trans state_order.2.2)

/-- A positive ratio of explicit analytic integrals; no stochastic gain identification. -/
theorem ratio_pos : 0 < cycleNumerator / cycleDuration := div_pos numerator_pos duration_pos

end Switching.ThreeLevelCycle

end
