import Switching.CubicAreaInversion

/-!
# Quantitative inversion of a cubic area law

A fifth-order area error gives a fourth-order deficit error. This module
supplies the algebraic inversion; its area-error hypothesis must still be
proved for the actual pair integral before the sharp expansion is claimed.
-/

noncomputable section
namespace Switching.CubicAreaRemainder
open Set Filter Asymptotics
open scoped Topology

theorem square_error_le {w t E : ℝ} (hw : 0 < w) (ht : 0 ≤ t) (hE : 0 ≤ E)
    (he : |w ^ 3 - t ^ 3| ≤ E * w ^ 5) :
    |w ^ 2 - t ^ 2| ≤ 2 * E * w ^ 4 := by
  have hp : 0 < w ^ 2 + w * t + t ^ 2 := by positivity
  have hi : |w ^ 2 - t ^ 2| * (w ^ 2 + w * t + t ^ 2) =
      |w ^ 3 - t ^ 3| * (w + t) := by
    rw [show w ^ 2 - t ^ 2 = (w - t) * (w + t) by ring,
      show w ^ 3 - t ^ 3 = (w - t) * (w ^ 2 + w * t + t ^ 2) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w + t), abs_of_pos hp]
    ring
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ w + t by positivity)
  rw [← hi] at hh
  have hb : E * w ^ 5 * (w + t) ≤
      (2 * E * w ^ 4) * (w ^ 2 + w * t + t ^ 2) := by
    have hn : 0 ≤ E * w ^ 4 * (w ^ 2 + w * t + 2 * t ^ 2) := by positivity
    nlinarith
  exact (mul_le_mul_iff_left₀ hp).mp (hh.trans hb)

theorem one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem one_third_square {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem one_third_fourth {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 4 = x ^ (4 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- Exact H=2cost is folded into this quantitative cubic approximation. -/
theorem area_error_to_square_error {K C cost w : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hc : 0 ≤ cost) (hw : 0 < w)
    (he : |K * w ^ 3 - 2 * cost| ≤ C * w ^ 5) :
    |w ^ 2 - (2 / K) ^ (2 / 3 : ℝ) * cost ^ (2 / 3 : ℝ)| ≤
      (2 * C / K) * w ^ 4 := by
  let t := (2 / K) ^ (1 / 3 : ℝ) * cost ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := by positivity
  have ht3 : t ^ 3 = 2 * cost / K := by
    dsimp only [t]
    rw [mul_pow, one_third_cube (by positivity), one_third_cube hc]
    ring
  have ht2 : t ^ 2 = (2 / K) ^ (2 / 3 : ℝ) * cost ^ (2 / 3 : ℝ) := by
    dsimp only [t]
    rw [mul_pow, one_third_square (by positivity), one_third_square hc]
  have he' : |w ^ 3 - t ^ 3| ≤ (C / K) * w ^ 5 := by
    have hid : K * |w ^ 3 - t ^ 3| = |K * w ^ 3 - 2 * cost| := by
      rw [show K * |w ^ 3 - t ^ 3| = |K * (w ^ 3 - t ^ 3)| by
        rw [abs_mul, abs_of_pos hK], ht3]
      congr 1
      field_simp
    apply (mul_le_mul_iff_right₀ hK).mp
    calc
      K * |w ^ 3 - t ^ 3| = |K * w ^ 3 - 2 * cost| := hid
      _ ≤ C * w ^ 5 := he
      _ = K * ((C / K) * w ^ 5) := by field_simp
  have hs := square_error_le hw ht (div_nonneg hC hK.le) he'
  rw [ht2] at hs
  convert hs using 1
  ring

/-- The leading width limit bounds w by a constant times cost^(1/3),
so a fifth-order area error becomes a big-O cost^(4/3) value error. -/
theorem square_remainder_isBigO {w : ℝ → ℝ} {K C L : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C)
    (hw : ∀ᶠ cost in 𝓝[>] (0 : ℝ), 0 < w cost)
    (ht : Tendsto (fun cost => w cost / cost ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 L))
    (he : ∀ᶠ cost in 𝓝[>] (0 : ℝ), |K * w cost ^ 3 - 2 * cost| ≤ C * w cost ^ 5) :
    IsBigO (𝓝[>] 0)
      (fun cost => w cost ^ 2 - (2 / K) ^ (2 / 3 : ℝ) * cost ^ (2 / 3 : ℝ))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
  let B := |L| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hLB : L < B := by dsimp [B]; linarith [le_abs_self L]
  refine IsBigO.of_bound ((2 * C / K) * B ^ 4) ?_
  filter_upwards [hw, he, ht.eventually (eventually_lt_nhds hLB), self_mem_nhdsWithin]
    with cost hwc hec hratio hc
  have hpow := Real.rpow_pos_of_pos hc (1 / 3 : ℝ)
  have hwb : w cost ≤ B * cost ^ (1 / 3 : ℝ) :=
    ((div_lt_iff₀ hpow).mp hratio).le
  have hfour := pow_le_pow_left₀ hwc.le hwb 4
  rw [mul_pow, one_third_fourth hc.le] at hfour
  have hs := (area_error_to_square_error hK hC hc.le hwc hec).trans
    (mul_le_mul_of_nonneg_left hfour (by positivity : 0 ≤ 2 * C / K))
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hc (4 / 3 : ℝ)),
    mul_assoc] using hs

end Switching.CubicAreaRemainder
end
