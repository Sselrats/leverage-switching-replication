import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth absolute-value barriers for singleton occupation estimates

The actual function `sqrt ((x-c)^2 + ε^2)` is smooth for `ε > 0`, has slope
bounded by one, nonnegative curvature, and curvature `1/ε` at `c`.
These deterministic facts will allow a stopped C² Itô formula to control
occupation of a singleton without assuming a transition density.

This module proves no stochastic occupation estimate or Itô formula.
-/

noncomputable section

namespace ItoPort.SmoothAbsBarrier

def value (c ε x : ℝ) : ℝ := Real.sqrt ((x - c) ^ 2 + ε ^ 2)
def slope (c ε x : ℝ) : ℝ := (x - c) / value c ε x
def curvature (c ε x : ℝ) : ℝ := ε ^ 2 / (value c ε x) ^ 3

theorem value_pos (c x : ℝ) {ε : ℝ} (hε : 0 < ε) : 0 < value c ε x := by
  unfold value
  positivity

theorem value_sq (c ε x : ℝ) : (value c ε x) ^ 2 = (x - c) ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem value_contDiff (c : ℝ) {ε : ℝ} (hε : 0 < ε) {n : WithTop ℕ∞} :
    ContDiff ℝ n (value c ε) :=
  (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
    (fun _ => ne_of_gt (by positivity))

theorem hasDerivAt_value (c x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (value c ε) (slope c ε x) x := by
  have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
  have hd := ((hsub.pow 2).add_const (ε ^ 2)).sqrt
    (ne_of_gt (show 0 < (x - c) ^ 2 + ε ^ 2 by positivity))
  convert hd using 1
  · rfl
  · dsimp [slope, value]
    field_simp

theorem deriv_value (c x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    deriv (value c ε) x = slope c ε x := (hasDerivAt_value c x hε).deriv

theorem hasDerivAt_slope (c x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (slope c ε) (curvature c ε x) x := by
  have hv := (value_pos c x hε).ne'
  have hsub : HasDerivAt (fun y : ℝ => y - c) 1 x := (hasDerivAt_id x).sub_const c
  have hd := hsub.div (hasDerivAt_value c x hε) hv
  convert hd using 1
  · rfl
  · dsimp [curvature, slope]
    field_simp
    nlinarith [value_sq c ε x]

theorem deriv_deriv_value (c x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    deriv (deriv (value c ε)) x = curvature c ε x := by
  have heq : deriv (value c ε) = slope c ε := funext fun y => deriv_value c y hε
  rw [heq]
  exact (hasDerivAt_slope c x hε).deriv

theorem abs_sub_le_value (c ε x : ℝ) : |x - c| ≤ value c ε x := by
  have hv : 0 ≤ value c ε x := Real.sqrt_nonneg _
  nlinarith [value_sq c ε x, sq_abs (x - c), sq_nonneg ε]

theorem slope_abs_le_one (c x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |slope c ε x| ≤ 1 := by
  rw [slope, abs_div, abs_of_pos (value_pos c x hε)]
  exact (div_le_one (value_pos c x hε)).mpr (abs_sub_le_value c ε x)

theorem value_le_abs_add (c x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    value c ε x ≤ |x - c| + ε := by
  have hv : 0 ≤ value c ε x := Real.sqrt_nonneg _
  have ha := abs_nonneg (x - c)
  nlinarith [value_sq c ε x, sq_abs (x - c), mul_nonneg ha hε]

theorem curvature_nonneg (c ε x : ℝ) : 0 ≤ curvature c ε x := by
  unfold curvature value
  positivity

theorem curvature_at_center (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    curvature c ε c = ε⁻¹ := by
  unfold curvature value
  rw [sub_self, zero_pow (by decide), zero_add, Real.sqrt_sq hε.le]
  field_simp

theorem singleton_le_scaled_curvature (c x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (if x = c then (1 : ℝ) else 0) ≤ ε * curvature c ε x := by
  split_ifs with hx
  · rw [hx, curvature_at_center c hε, mul_inv_cancel₀ hε.ne']
  · exact mul_nonneg hε.le (curvature_nonneg c ε x)

end ItoPort.SmoothAbsBarrier
