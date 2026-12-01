import Switching.PairSmallCostAsymptotic
import Switching.CubicAreaRemainder

/-!
# The actual value deficit in the symmetric quadratic coordinate

The amplitude is sqrt(2 D/A), defined using the actual pair measure value.
These identities and limits prepare the precise area expansion. They do
not by themselves assert a fifth-order actual-area remainder.
-/

noncomputable section
namespace Switching.PairDeficitScale
open Set Filter Asymptotics
open scoped Topology

def amplitude (F eta i j cost : ℝ) : ℝ :=
  Real.sqrt (PairSmallCostAsymptotic.deficit F eta i j cost /
    (PairCurveSmooth.peakCurvature F eta i j / 2))

def areaCoefficient (F eta i j : ℝ) : ℝ :=
  2 * PairCurveSmooth.peakCurvature F eta i j /
    (3 * GreenPoisson.flux F (PairArea.peak eta i j))

theorem areaCoefficient_pos {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) : 0 < areaCoefficient F eta i j := by
  have hA := PairCurveSmooth.peakCurvature_pos hF heta hi hij
  have hq := GreenPoisson.flux_pos hF
    (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij))
  unfold areaCoefficient
  positivity

theorem eventually_amplitude_pos {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), 0 < amplitude F eta i j cost := by
  have hA := PairCurveSmooth.peakCurvature_pos hF heta hi hij
  filter_upwards [PairSmallCostAsymptotic.eventually_deficit_pos hF heta hi hij] with cost hD
  unfold amplitude
  positivity

theorem eventually_deficit_eq {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), PairSmallCostAsymptotic.deficit F eta i j cost =
      (PairCurveSmooth.peakCurvature F eta i j / 2) * amplitude F eta i j cost ^ 2 := by
  have ha : 0 < PairCurveSmooth.peakCurvature F eta i j / 2 :=
    div_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij) (by norm_num)
  filter_upwards [PairSmallCostAsymptotic.eventually_deficit_pos hF heta hi hij] with cost hD
  rw [amplitude, Real.sq_sqrt (div_nonneg hD.le ha.le)]
  exact (mul_div_cancel₀ _ ha.ne').symm

theorem amplitude_tendsto_zero {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (amplitude F eta i j) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((PairSmallCostAsymptotic.deficit_tendsto_zero hF heta hi hij).div_const
    (PairCurveSmooth.peakCurvature F eta i j / 2)).sqrt
  change Tendsto (fun cost => Real.sqrt (PairSmallCostAsymptotic.deficit F eta i j cost /
    (PairCurveSmooth.peakCurvature F eta i j / 2))) _ _
  simpa only [zero_div, Real.sqrt_zero] using ht

theorem amplitude_div_cost_pow_tendsto {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => amplitude F eta i j cost / cost ^ (1 / 3 : ℝ))
      (𝓝[>] 0) (𝓝 (Real.sqrt (PairSmallCostAsymptotic.coefficient F eta i j /
        (PairCurveSmooth.peakCurvature F eta i j / 2)))) := by
  have hA := PairCurveSmooth.peakCurvature_pos hF heta hi hij
  have ht := ((PairSmallCostAsymptotic.deficit_div_cost_pow_tendsto hF heta hi hij).div_const
    (PairCurveSmooth.peakCurvature F eta i j / 2)).sqrt
  apply ht.congr'
  filter_upwards [PairSmallCostAsymptotic.eventually_deficit_pos hF heta hi hij,
    self_mem_nhdsWithin] with cost hD hc
  have he : PairSmallCostAsymptotic.deficit F eta i j cost / cost ^ (2 / 3 : ℝ) /
      (PairCurveSmooth.peakCurvature F eta i j / 2) =
      (PairSmallCostAsymptotic.deficit F eta i j cost /
        (PairCurveSmooth.peakCurvature F eta i j / 2)) / cost ^ (2 / 3 : ℝ) := by ring
  rw [he, Real.sqrt_div (by positivity)]
  have hs : Real.sqrt (cost ^ (2 / 3 : ℝ)) = cost ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hc.le]
    norm_num
  rw [hs]
  rfl

theorem scaled_coefficient_eq {A q : ℝ} (hA : 0 < A) (hq : 0 < q) :
    (A / 2) * (2 / (2 * A / (3 * q))) ^ (2 / 3 : ℝ) =
      CubicAreaInversion.coefficient A q := by
  have he : (2 : ℝ) / (2 * A / (3 * q)) = 3 * q / A := by field_simp
  rw [he]
  apply (pow_left_inj₀ (by positivity)
    (CubicAreaInversion.coefficient_pos hA hq).le (by decide : 3 ≠ 0)).mp
  have hp : ((3 * q / A) ^ (2 / 3 : ℝ)) ^ 3 = (3 * q / A) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 3 * q / A)]
    norm_num
  rw [mul_pow, hp, CubicAreaInversion.coefficient_cube hA.le hq.le]
  field_simp
  ring

/-- Conditional final inversion: the only additional input is a genuine
fifth-order error bound for the actual area equation. The following theorem
does not supply that analytic input itself. -/
theorem deficit_remainder_isBigO_of_area_error {F eta i j C : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hC : 0 ≤ C)
    (he : ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      |areaCoefficient F eta i j * amplitude F eta i j cost ^ 3 - 2 * cost| ≤
        C * amplitude F eta i j cost ^ 5) :
    IsBigO (𝓝[>] 0)
      (fun cost => PairSmallCostAsymptotic.deficit F eta i j cost -
        PairSmallCostAsymptotic.coefficient F eta i j * cost ^ (2 / 3 : ℝ))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
  have hsq := CubicAreaRemainder.square_remainder_isBigO
    (areaCoefficient_pos hF heta hi hij) hC (eventually_amplitude_pos hF heta hi hij)
    (amplitude_div_cost_pow_tendsto hF heta hi hij) he
  have hmul := hsq.const_mul_left (PairCurveSmooth.peakCurvature F eta i j / 2)
  have hcoef : (PairCurveSmooth.peakCurvature F eta i j / 2) *
      (2 / areaCoefficient F eta i j) ^ (2 / 3 : ℝ) =
      PairSmallCostAsymptotic.coefficient F eta i j :=
    scaled_coefficient_eq (PairCurveSmooth.peakCurvature_pos hF heta hi hij)
      (GreenPoisson.flux_pos hF (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)))
  apply hmul.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_deficit_eq hF heta hi hij] with cost hd
  rw [mul_sub, ← hd, ← mul_assoc, hcoef]

end Switching.PairDeficitScale
end
