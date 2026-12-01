import Switching.PairCurveSmooth
import Switching.PairAreaQuadraticBounds
import Switching.CubicAreaInversion

/-!
# The actual pair value's leading small-cost coefficient

Local quadratic curve bounds and flux continuity sandwich the genuine
area at the actual measure value. Canonical attaining bands localize in
that neighborhood. The exact area equation then gives the two-thirds
deficit limit for every positive premium. No stochastic identification or
four-thirds remainder estimate is asserted.
-/

noncomputable section
namespace Switching.PairSmallCostAsymptotic
open Set Filter
open scoped Topology

def deficit (F eta i j cost : ℝ) : ℝ :=
  PairArea.curve F eta i j (PairArea.peak eta i j) -
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta

def coefficient (F eta i j : ℝ) : ℝ :=
  CubicAreaInversion.coefficient (PairCurveSmooth.peakCurvature F eta i j)
    (GreenPoisson.flux F (PairArea.peak eta i j))

def areaCoefficient (F eta i j : ℝ) : ℝ :=
  4 / (3 * GreenPoisson.flux F (PairArea.peak eta i j) *
    Real.sqrt (PairCurveSmooth.peakCurvature F eta i j / 2))

def areaRatio (F eta i j cost : ℝ) : ℝ :=
  PairArea.area F eta i j (GeneralPairActiveRoots.value F eta i j cost) /
    (deficit F eta i j cost * Real.sqrt (deficit F eta i j cost))

theorem coefficient_pos {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) : 0 < coefficient F eta i j :=
  CubicAreaInversion.coefficient_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij)
    (GreenPoisson.flux_pos hF (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)))

theorem areaCoefficient_pos {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) : 0 < areaCoefficient F eta i j := by
  have hA := PairCurveSmooth.peakCurvature_pos hF heta hi hij
  have hq := GreenPoisson.flux_pos hF (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij))
  unfold areaCoefficient
  positivity

theorem eventually_deficit_pos {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), 0 < deficit F eta i j cost := by
  filter_upwards [GeneralPairActiveRoots.eventually_band hF heta hi hij] with cost hb
  exact PairAreaQuadraticBounds.deficit_pos hb

theorem eventually_area_eq {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      PairArea.area F eta i j (GeneralPairActiveRoots.value F eta i j cost) = 2 * cost := by
  filter_upwards [GeneralPairActiveRoots.eventually_band hF heta hi hij] with cost hb
  exact hb.area_eq

theorem deficit_tendsto_zero {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (deficit F eta i j) (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (fun cost => PairArea.curve F eta i j (PairArea.peak eta i j) -
    BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta) _ _
  simpa only [sub_self] using
    (GeneralSmallCostPair.value_tendsto_peak hF heta hi hij).const_sub
      (PairArea.curve F eta i j (PairArea.peak eta i j))

/-- Normalize the exact quadratic-area integral by its three-halves
deficit factor. All denominators here are strictly positive. -/
theorem quadratic_area_ratio_eq {D a q : ℝ} (hD : 0 < D) (ha : 0 < a) (hq : 0 < q) :
    ((4 / 3 : ℝ) * D * Real.sqrt (D / a) / q) / (D * Real.sqrt D) =
      4 / (3 * q * Real.sqrt a) := by
  rw [Real.sqrt_div hD.le]
  have hsD := Real.sqrt_pos.mpr hD
  have hsa := Real.sqrt_pos.mpr ha
  field_simp

/-- For every small positive tolerance, the actual area ratio is eventually
between the two explicit quadratic comparison constants. -/
theorem eventually_areaRatio_bounds {F eta i j ε : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (hε : 0 < ε)
    (hεA : ε < PairCurveSmooth.peakCurvature F eta i j / 2)
    (hεq : ε < GreenPoisson.flux F (PairArea.peak eta i j)) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      4 / (3 * (GreenPoisson.flux F (PairArea.peak eta i j) + ε) *
        Real.sqrt (PairCurveSmooth.peakCurvature F eta i j / 2 + ε)) ≤ areaRatio F eta i j cost ∧
      areaRatio F eta i j cost ≤
        4 / (3 * (GreenPoisson.flux F (PairArea.peak eta i j) - ε) *
          Real.sqrt (PairCurveSmooth.peakCurvature F eta i j / 2 - ε)) := by
  let p := PairArea.peak eta i j
  let a := PairCurveSmooth.peakCurvature F eta i j / 2
  let q := GreenPoisson.flux F p
  obtain ⟨r, hr, hrp, hlocal⟩ := PairCurveSmooth.exists_quadratic_flux_bounds hF heta hi hij hε hε
  have hquad : ∀ y ∈ Icc (p - r) (p + r),
      (a - ε) * (y - p) ^ 2 ≤ PairArea.curve F eta i j p - PairArea.curve F eta i j y ∧
      PairArea.curve F eta i j p - PairArea.curve F eta i j y ≤ (a + ε) * (y - p) ^ 2 := by
    intro y hy
    exact (hlocal y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).1
  have hflux : ∀ y ∈ Icc (p - r) (p + r),
      q - ε ≤ GreenPoisson.flux F y ∧ GreenPoisson.flux F y ≤ q + ε := by
    intro y hy
    have h := abs_le.mp (hlocal y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have haLo : 0 < a - ε := sub_pos.mpr hεA
  have haHi : 0 < a + ε := by linarith
  have hqLo : 0 < q - ε := sub_pos.mpr hεq
  have hqHi : 0 < q + ε := by linarith
  have hl := GeneralPairActiveRoots.lower_tendsto_peak hF heta hi hij
  have hu := GeneralPairActiveRoots.upper_tendsto_peak hF heta hi hij
  filter_upwards [GeneralPairActiveRoots.eventually_band hF heta hi hij,
    hl.eventually (eventually_gt_nhds (show p - r < p by linarith)),
    hu.eventually (eventually_lt_nhds (show p < p + r by linarith))] with cost hb hlu hwu
  have hbnd := PairAreaQuadraticBounds.area_bounds hb hr.le (sub_pos.mpr hrp).le haLo haHi hqLo
    hlu.le hwu.le hquad hflux
  have hD := PairAreaQuadraticBounds.deficit_pos hb
  have hden : 0 < PairAreaQuadraticBounds.deficit F eta i j (GeneralPairActiveRoots.value F eta i j cost) *
      Real.sqrt (PairAreaQuadraticBounds.deficit F eta i j (GeneralPairActiveRoots.value F eta i j cost)) :=
    mul_pos hD (Real.sqrt_pos.mpr hD)
  have hL := div_le_div_of_nonneg_right hbnd.1 hden.le
  have hU := div_le_div_of_nonneg_right hbnd.2 hden.le
  rw [quadratic_area_ratio_eq hD haHi hqHi] at hL
  rw [quadratic_area_ratio_eq hD haLo hqLo] at hU
  exact ⟨hL, hU⟩

/-- The actual area, evaluated at the original balanced-measure value,
has the local three-halves asymptotic with the exact peak coefficient. -/
theorem areaRatio_tendsto {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (areaRatio F eta i j) (𝓝[>] 0) (𝓝 (areaCoefficient F eta i j)) := by
  let a := PairCurveSmooth.peakCurvature F eta i j / 2
  let q := GreenPoisson.flux F (PairArea.peak eta i j)
  have ha : 0 < a := div_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij) (by norm_num)
  have hq : 0 < q := GreenPoisson.flux_pos hF
    (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij))
  let lower := fun ε : ℝ => 4 / (3 * (q + ε) * Real.sqrt (a + ε))
  let upper := fun ε : ℝ => 4 / (3 * (q - ε) * Real.sqrt (a - ε))
  have hlc : ContinuousAt lower 0 := by
    apply continuousAt_const.div
      ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).mul
        (continuousAt_const.add continuousAt_id).sqrt)
    dsimp
    simp only [add_zero]
    positivity
  have huc : ContinuousAt upper 0 := by
    apply continuousAt_const.div
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
        (continuousAt_const.sub continuousAt_id).sqrt)
    dsimp
    simp only [sub_zero]
    positivity
  apply CubicAreaInversion.limit_of_parameter_bounds (E := min a q) (lower := lower) (upper := upper)
    (lt_min ha hq)
  · simpa only [lower, add_zero, areaCoefficient, a, q] using
      hlc.tendsto.mono_left nhdsWithin_le_nhds
  · simpa only [upper, sub_zero, areaCoefficient, a, q] using
      huc.tendsto.mono_left nhdsWithin_le_nhds
  · intro ε hε hE
    exact eventually_areaRatio_bounds hF heta hi hij hε
      (lt_of_lt_of_le hE (min_le_left _ _)) (lt_of_lt_of_le hE (min_le_right _ _))

/-- The actual pair value's loss relative to the frictionless peak is
asymptotic to the manuscript's coefficient times cost^(2/3). -/
theorem deficit_div_cost_pow_tendsto {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (fun cost => deficit F eta i j cost / cost ^ (2 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 (coefficient F eta i j)) := by
  have ht := CubicAreaInversion.deficit_limit_of_sqrt_area_ratio
    (areaCoefficient_pos hF heta hi hij) (eventually_deficit_pos hF heta hi hij)
    (eventually_area_eq hF heta hi hij) (areaRatio_tendsto hF heta hi hij)
  have he := CubicAreaInversion.inverted_coefficient_eq
    (PairCurveSmooth.peakCurvature_pos hF heta hi hij)
    (GreenPoisson.flux_pos hF (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)))
  simpa only [areaCoefficient, he, coefficient] using ht

end Switching.PairSmallCostAsymptotic
end
