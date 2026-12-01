import Switching.ThreeLevelDuration
import Switching.ContactArea

/-!
# Finite rational enclosures for the actual shape-two area integrals

The inputs to the enclosures are finite Taylor and logarithm sums. Their
remainders are proved in Lean, and the enclosed functions are the actual
Gamma-normalized duration, pair area, and compatible coupling. No external
interval arithmetic result is an assumption of these theorems.

This supplies arithmetic infrastructure for the numerical example with
`F = 2`; it does not assert the complete cost cover or the numerical
adjacent-optimality endpoint in Proposition 4.3.
-/

noncomputable section

namespace ItoPort.ShapeTwoIntervalKernel

open Switching Set MeasureTheory
open scoped BigOperators

/-- Lower bound on the oriented Theta integral on a positive increasing band. -/
def thetaIntegralLower (N : ℕ) (a b : ℝ) : ℝ :=
  ThetaPolynomial.primitive N b -
    (ThetaPolynomial.primitive N a + 2 * ThetaPolynomial.primitiveTerm N a)

/-- Upper bound on the oriented Theta integral on a positive increasing band. -/
def thetaIntegralUpper (N : ℕ) (a b : ℝ) : ℝ :=
  ThetaPolynomial.primitive N b + 2 * ThetaPolynomial.primitiveTerm N b -
    ThetaPolynomial.primitive N a

theorem thetaIntegral_bounds (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hratio : 2 * b / ((N : ℝ) + 1) ≤ 1 / 2) :
    thetaIntegralLower N a b ≤
        ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral a ∧
      ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral a ≤
        thetaIntegralUpper N a b := by
  have hra : 2 * a / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith : 2 * a ≤ 2 * b) (by positivity)).trans hratio
  have hal := ThetaTaylor.primitive_le_integral_theta N ha
  have hau := ThetaTaylor.integral_theta_le_primitive_add N ha hra
  have hbl := ThetaTaylor.primitive_le_integral_theta N (ha.trans hab)
  have hbu := ThetaTaylor.integral_theta_le_primitive_add N (ha.trans hab) hratio
  change _ ≤ ThreeLevelDuration.thetaIntegral a at hal
  change ThreeLevelDuration.thetaIntegral a ≤ _ at hau
  change _ ≤ ThreeLevelDuration.thetaIntegral b at hbl
  change ThreeLevelDuration.thetaIntegral b ≤ _ at hbu
  constructor <;> dsimp [thetaIntegralLower, thetaIntegralUpper] <;> linarith

/-- The finite odd-power logarithm sum at `(b-a)/(b+a)`. -/
def logLower (M : ℕ) (a b : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.range M, ((b - a) / (b + a)) ^ (2 * n + 1) / (2 * n + 1)

/-- A proved geometric remainder completes the logarithm upper bound. -/
def logUpper (M : ℕ) (a b : ℝ) : ℝ :=
  logLower M a b +
    2 * ((b - a) / (b + a)) ^ (2 * M + 1) / (1 - ((b - a) / (b + a)) ^ 2)

theorem log_ratio_bounds (M : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logLower M a b ≤ Real.log (b / a) ∧ Real.log (b / a) ≤ logUpper M a b := by
  let z := (b - a) / (b + a)
  have hba : 0 < b + a := by linarith
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hab) hba.le
  have hz1 : z < 1 := (div_lt_one hba).mpr (by linarith)
  have heq : (1 + z) / (1 - z) = b / a := by
    dsimp [z]
    field_simp [ha.ne', hba.ne']
    ring
  have hl := Real.sum_range_le_log_div hz0 hz1 M
  have hu := Real.log_div_le_sum_range_add hz0 hz1 M
  rw [heq] at hl hu
  constructor
  · change 2 * (∑ n ∈ Finset.range M, z ^ (2 * n + 1) / (2 * n + 1)) ≤ _
    linarith
  · change _ ≤ 2 * (∑ n ∈ Finset.range M, z ^ (2 * n + 1) / (2 * n + 1)) +
        2 * z ^ (2 * M + 1) / (1 - z ^ 2)
    rw [show 2 * z ^ (2 * M + 1) / (1 - z ^ 2) =
      2 * (z ^ (2 * M + 1) / (1 - z ^ 2)) by ring]
    linarith

/-- Computable lower endpoint for the actual reciprocal-flux integral. -/
def durationLower (N M : ℕ) (a b : ℝ) : ℝ :=
  (2 * a)⁻¹ - (2 * b)⁻¹ + logLower M a b + thetaIntegralLower N a b

/-- Computable upper endpoint for the actual reciprocal-flux integral. -/
def durationUpper (N M : ℕ) (a b : ℝ) : ℝ :=
  (2 * a)⁻¹ - (2 * b)⁻¹ + logUpper M a b + thetaIntegralUpper N a b

theorem duration_bounds (N M : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hratio : 2 * b / ((N : ℝ) + 1) ≤ 1 / 2) :
    durationLower N M a b ≤ CycleNumerator.duration 2 a b ∧
      CycleNumerator.duration 2 a b ≤ durationUpper N M a b := by
  have ht := thetaIntegral_bounds N ha.le hab hratio
  have hl := log_ratio_bounds M ha hab
  rw [ThreeLevelDuration.duration_two_eq ha hab, ThreeLevelDuration.theta_integral_sub]
  constructor <;> dsimp [durationLower, durationUpper] <;> linarith [ht.1, ht.2, hl.1, hl.2]

/-- The same finite bounds apply to differences of the actual scale primitive. -/
theorem scale_increment_bounds (N M : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hratio : 2 * b / ((N : ℝ) + 1) ≤ 1 / 2) :
    durationLower N M a b ≤ ContactArea.E 2 b - ContactArea.E 2 a ∧
      ContactArea.E 2 b - ContactArea.E 2 a ≤ durationUpper N M a b := by
  rw [ContactArea.E_sub_eq_duration (by norm_num) ha (ha.trans_le hab)]
  exact duration_bounds N M ha hab hratio

/-- The actual `P/q` primitive is the Theta primitive, up to its base point. -/
theorem upward_increment_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContactArea.A 2 b - ContactArea.A 2 a =
      ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral a := by
  rw [ContactArea.A_sub_eq_upward (by norm_num) ha hb,
    ← ThreeLevelDuration.theta_integral_sub]
  unfold GreenPoisson.upward
  apply intervalIntegral.integral_congr
  intro x hx
  exact CIRRatio.gamma_cumulative_div_flux (by norm_num) ((lt_min ha hb).trans_le hx.1)

/-- Exact shape-two area formula, retaining arbitrary real reward coefficients. -/
theorem bandArea_eq (eta i j g : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PairArea.bandArea 2 eta i j a b g =
      (PairCost.meanReward eta i - g) * CycleNumerator.duration 2 a b +
      ((j - i) * (eta - (i + j) / 2)) *
        (ThreeLevelDuration.thetaIntegral b - ThreeLevelDuration.thetaIntegral a) +
      (j - i) * ((i + j) / 2) * (b - a) := by
  rw [ContactArea.bandArea_eq_primitive (by norm_num) ha hb]
  have hE := ContactArea.E_sub_eq_duration (by norm_num : (1 : ℝ) < 2) ha hb
  have hA := upward_increment_eq ha hb
  unfold ContactArea.curvePrimitive
  rw [← hE, ← hA]
  ring

private theorem mul_bounds {l x u : ℝ} (c : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (c * l) (c * u) ≤ c * x ∧ c * x ≤ max (c * l) (c * u) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc),
      (mul_le_mul_of_nonneg_left hu hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu hc),
      (mul_le_mul_of_nonpos_left hl hc).trans (le_max_left _ _)⟩

/-- Lower area endpoint; `min` handles both signs of every coefficient. -/
def areaLower (N M : ℕ) (eta i j a b g : ℝ) : ℝ :=
  min ((PairCost.meanReward eta i - g) * durationLower N M a b)
    ((PairCost.meanReward eta i - g) * durationUpper N M a b) +
  min (((j - i) * (eta - (i + j) / 2)) * thetaIntegralLower N a b)
    (((j - i) * (eta - (i + j) / 2)) * thetaIntegralUpper N a b) +
  (j - i) * ((i + j) / 2) * (b - a)

/-- Upper area endpoint; no sign assumption on the proposed reward is needed. -/
def areaUpper (N M : ℕ) (eta i j a b g : ℝ) : ℝ :=
  max ((PairCost.meanReward eta i - g) * durationLower N M a b)
    ((PairCost.meanReward eta i - g) * durationUpper N M a b) +
  max (((j - i) * (eta - (i + j) / 2)) * thetaIntegralLower N a b)
    (((j - i) * (eta - (i + j) / 2)) * thetaIntegralUpper N a b) +
  (j - i) * ((i + j) / 2) * (b - a)

theorem bandArea_bounds (N M : ℕ) (eta i j g : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hratio : 2 * b / ((N : ℝ) + 1) ≤ 1 / 2) :
    areaLower N M eta i j a b g ≤ PairArea.bandArea 2 eta i j a b g ∧
      PairArea.bandArea 2 eta i j a b g ≤ areaUpper N M eta i j a b g := by
  have hd := duration_bounds N M ha hab hratio
  have ht := thetaIntegral_bounds N ha.le hab hratio
  have hd' := mul_bounds (PairCost.meanReward eta i - g) hd.1 hd.2
  have ht' := mul_bounds ((j - i) * (eta - (i + j) / 2)) ht.1 ht.2
  rw [bandArea_eq eta i j g ha (ha.trans_le hab)]
  constructor <;> dsimp [areaLower, areaUpper] <;> linarith [hd'.1, hd'.2, ht'.1, ht'.2]

/-- Finite inequalities certify actual strict area signs. -/
theorem bandArea_strict_bounds (N M : ℕ) (eta i j g l u : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hratio : 2 * b / ((N : ℝ) + 1) ≤ 1 / 2)
    (hl : l < areaLower N M eta i j a b g)
    (hu : areaUpper N M eta i j a b g < u) :
    l < PairArea.bandArea 2 eta i j a b g ∧ PairArea.bandArea 2 eta i j a b g < u := by
  have h := bandArea_bounds N M eta i j g ha hab hratio
  exact ⟨hl.trans_le h.1, h.2.trans_lt hu⟩

/-- The lower branch in `Q` is oriented from `a` down to `gamma`. -/
theorem coupling_eq_areas (eta g k gamma a beta : ℝ) :
    CompatibleAreas.coupling 2 eta g k gamma a beta =
      PairArea.bandArea 2 eta 1 2 a beta (g - k) -
      PairArea.bandArea 2 eta 2 3 gamma a (PairCost.meanReward eta 2 + k) := by
  have heq : CompatibleAreas.coupling 2 eta g k gamma a beta =
      PairArea.bandArea 2 eta 1 2 a beta (g - k) +
      PairArea.bandArea 2 eta 2 3 a gamma (PairCost.meanReward eta 2 + k) := by
    unfold CompatibleAreas.coupling PairArea.bandArea CompatibleAreas.middleIncrement
    congr 1 <;> apply intervalIntegral.integral_congr <;> intro x hx <;> ring
  rw [heq]
  have hswap : PairArea.bandArea 2 eta 2 3 a gamma (PairCost.meanReward eta 2 + k) =
      -PairArea.bandArea 2 eta 2 3 gamma a (PairCost.meanReward eta 2 + k) := by
    exact intervalIntegral.integral_symm _ _
  rw [hswap]
  ring

def couplingLower (N M : ℕ) (eta g k gamma a beta : ℝ) : ℝ :=
  areaLower N M eta 1 2 a beta (g - k) -
    areaUpper N M eta 2 3 gamma a (PairCost.meanReward eta 2 + k)

def couplingUpper (N M : ℕ) (eta g k gamma a beta : ℝ) : ℝ :=
  areaUpper N M eta 1 2 a beta (g - k) -
    areaLower N M eta 2 3 gamma a (PairCost.meanReward eta 2 + k)

/-- The numerical coupling enclosure respects the reversed lower integral. -/
theorem coupling_bounds (N M : ℕ) (eta g k : ℝ) {gamma a beta : ℝ}
    (hg : 0 < gamma) (hga : gamma ≤ a) (hab : a ≤ beta)
    (hratio : 2 * beta / ((N : ℝ) + 1) ≤ 1 / 2) :
    couplingLower N M eta g k gamma a beta ≤
        CompatibleAreas.coupling 2 eta g k gamma a beta ∧
      CompatibleAreas.coupling 2 eta g k gamma a beta ≤
        couplingUpper N M eta g k gamma a beta := by
  have hra : 2 * a / ((N : ℝ) + 1) ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (by linarith : 2 * a ≤ 2 * beta) (by positivity)).trans hratio
  have h12 := bandArea_bounds N M eta 1 2 (g - k) (hg.trans_le hga) hab hratio
  have h23 := bandArea_bounds N M eta 2 3 (PairCost.meanReward eta 2 + k) hg hga hra
  rw [coupling_eq_areas]
  constructor <;> dsimp [couplingLower, couplingUpper] <;>
    linarith [h12.1, h12.2, h23.1, h23.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- An actual duration enclosure near the pair-12 contact band in Proposition 4.3. -/
theorem contact_band_duration_bounds :
    (3146628 / 1000000 : ℝ) < CycleNumerator.duration 2 (6505 / 10000) (14566 / 10000) ∧
      CycleNumerator.duration 2 (6505 / 10000) (14566 / 10000) < 3146629 / 1000000 := by
  have h := duration_bounds 20 20 (a := (6505 / 10000 : ℝ)) (b := 14566 / 10000)
    (by norm_num) (by norm_num) (by norm_num)
  have hl : (3146628 / 1000000 : ℝ) < durationLower 20 20 (6505 / 10000) (14566 / 10000) := by
    norm_num [durationLower, logLower, thetaIntegralLower, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  have hu : durationUpper 20 20 (6505 / 10000) (14566 / 10000) < (3146629 / 1000000 : ℝ) := by
    norm_num [durationUpper, logUpper, logLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  exact ⟨hl.trans_le h.1, h.2.trans_lt hu⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The level is a rational test level, not an assumed optimal pair reward. -/
theorem contact_band_area_bounds :
    (121549 / 1000000 : ℝ) <
        PairArea.bandArea 2 (3 / 2) 1 2 (6505 / 10000) (14566 / 10000) (134564 / 100000) ∧
      PairArea.bandArea 2 (3 / 2) 1 2 (6505 / 10000) (14566 / 10000) (134564 / 100000) <
        121550 / 1000000 := by
  apply bandArea_strict_bounds 20 20 (3 / 2) 1 2 (134564 / 100000)
    (121549 / 1000000) (121550 / 1000000) (by norm_num) (by norm_num) (by norm_num)
  · norm_num [areaLower, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]
  · norm_num [areaUpper, PairCost.meanReward, durationLower, durationUpper, logLower, logUpper,
      thetaIntegralLower, thetaIntegralUpper, ThetaPolynomial.primitive,
      ThetaPolynomial.primitiveTerm, Finset.sum_range_succ, Nat.factorial_succ]

/-- A fixed rational band earns strictly more than the rational test level at
the stated cost. This is an actual band objective, without root assumptions. -/
theorem contact_band_value_lower :
    (134564 / 100000 : ℝ) <
      PairArea.bandValue 2 (3 / 2) (6077 / 100000) 1 2 (6505 / 10000) (14566 / 10000) := by
  have hd : 0 < CycleNumerator.duration 2 (6505 / 10000) (14566 / 10000) :=
    lt_trans (by norm_num) contact_band_duration_bounds.1
  have h := contact_band_area_bounds.1
  rw [PairArea.bandArea_eq (by norm_num) (by norm_num) (by norm_num)] at h
  unfold PairArea.bandValue
  apply (lt_div_iff₀ hd).mpr
  linarith

end ItoPort.ShapeTwoIntervalKernel
