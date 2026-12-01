import Switching.PairAreaCoordinate
import Switching.PairQuadraticCoordinate
import Switching.PairCoordinateRoots

/-!
# The actual pair value's sharp four-thirds remainder

The coordinate is constructed from the actual CIR density factor and the
inverse function theorem. Its endpoints are identified with the actual
canonical optimal roots. Substitution and odd cancellation therefore apply
to the genuine area equation. No area expansion or endpoint regularity is
an extra premise of the final estimate.
-/

noncomputable section
namespace Switching.PairSharpSmallCost
open Set Filter Asymptotics
open scoped Topology

theorem eventually_coordinates {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      PairAreaCoordinate.Coordinates F eta i j (GeneralPairActiveRoots.value F eta i j cost)
        (GeneralPairActiveRoots.lower F eta i j cost) (GeneralPairActiveRoots.upper F eta i j cost)
        (PairCurveSmooth.peakCurvature F eta i j / 2) (PairDeficitScale.amplitude F eta i j cost)
        (PairQuadraticCoordinate.position hF heta hi hij) := by
  obtain ⟨r, hr, hlocal, hmono⟩ := PairQuadraticCoordinate.exists_local_interval hF heta hi hij
  have hroots := PairCoordinateRoots.eventually_canonical_roots_eq_of_coordinate hF heta hi hij
    (PairQuadraticCoordinate.position_zero hF heta hi hij)
    (PairQuadraticCoordinate.position_contDiffAt hF heta hi hij).continuousAt
    ⟨r, hr, hmono⟩ (PairQuadraticCoordinate.eventually_deficit_eq hF heta hi hij)
  filter_upwards [hroots, PairDeficitScale.eventually_amplitude_pos hF heta hi hij,
    (PairDeficitScale.amplitude_tendsto_zero hF heta hi hij).eventually (eventually_lt_nhds hr),
    PairDeficitScale.eventually_deficit_eq hF heta hi hij] with cost hroot ha har hD
  have hmem {t : ℝ} (ht : t ∈ Icc (-PairDeficitScale.amplitude F eta i j cost)
      (PairDeficitScale.amplitude F eta i j cost)) : t ∈ Icc (-r) r :=
    ⟨by linarith [ht.1], ht.2.trans har.le⟩
  refine ⟨ha.le, div_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij) (by norm_num),
    hroot.1.symm, hroot.2.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (hlocal t (hmem ht)).2.1
  · intro t ht
    exact ((hlocal t (hmem ht)).1.differentiableAt (by norm_num)).hasDerivAt
  · intro t ht
    have hd : ContDiffAt ℝ 2 (deriv (PairQuadraticCoordinate.position hF heta hi hij)) t :=
      (hlocal t (hmem ht)).1.derivWithin (by norm_num)
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    exact (hlocal t (hmem ht)).2.2.2.1
  · change PairArea.curve F eta i j (PairArea.peak eta i j) -
      GeneralPairActiveRoots.value F eta i j cost = _ at hD
    linarith

/-- The actual area error is fifth-order in the actual deficit amplitude. -/
theorem exists_eventual_area_error {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      |PairDeficitScale.areaCoefficient F eta i j * PairDeficitScale.amplitude F eta i j cost ^ 3 -
        2 * cost| ≤ C * PairDeficitScale.amplitude F eta i j cost ^ 5 := by
  have hx0 : 0 < PairQuadraticCoordinate.position hF heta hi hij 0 := by
    rw [PairQuadraticCoordinate.position_zero]
    exact PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)
  have hk := PairAreaCoordinate.weight_contDiffAt
    (a := PairCurveSmooth.peakCurvature F eta i j / 2) hF
    (PairQuadraticCoordinate.position_contDiffAt hF heta hi hij) hx0
  obtain ⟨r, C, hr, hC, hbound⟩ :=
    PairAreaCoordinate.exists_cost_remainder_bound (eta := eta) (i := i) (j := j) hk
  refine ⟨(4 / 15 : ℝ) * C, by positivity, ?_⟩
  filter_upwards [eventually_coordinates hF heta hi hij,
    GeneralPairActiveRoots.eventually_band hF heta hi hij,
    (PairDeficitScale.amplitude_tendsto_zero hF heta hi hij).eventually (eventually_lt_nhds hr)]
    with cost hc hb har
  have he := hbound hb hc har.le
  have hcoef : (4 / 3 : ℝ) * PairAreaCoordinate.weight F
      (PairCurveSmooth.peakCurvature F eta i j / 2) (PairQuadraticCoordinate.position hF heta hi hij) 0 =
      PairDeficitScale.areaCoefficient F eta i j := by
    rw [PairAreaCoordinate.weight_zero (PairQuadraticCoordinate.position_zero hF heta hi hij)
      (PairQuadraticCoordinate.position_hasDerivAt_zero hF heta hi hij)]
    unfold PairDeficitScale.areaCoefficient
    ring
  rw [hcoef, abs_sub_comm] at he
  exact he

/-- The sharp remainder for the original balanced-measure pair value,
with only the manuscript's parameter assumptions. -/
theorem deficit_remainder_isBigO {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    IsBigO (𝓝[>] 0)
      (fun cost => PairSmallCostAsymptotic.deficit F eta i j cost -
        PairSmallCostAsymptotic.coefficient F eta i j * cost ^ (2 / 3 : ℝ))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
  obtain ⟨C, hC, he⟩ := exists_eventual_area_error hF heta hi hij
  exact PairDeficitScale.deficit_remainder_isBigO_of_area_error hF heta hi hij hC he

theorem value_remainder_isBigO {F eta i j : ℝ} (hF : 1 < F)
    (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    IsBigO (𝓝[>] 0)
      (fun cost => BalancedPremium.value F 1 (PairBandValue.levels i j) (fun _ => 0) cost eta -
        (PairArea.curve F eta i j (PairArea.peak eta i j) -
          PairSmallCostAsymptotic.coefficient F eta i j * cost ^ (2 / 3 : ℝ)))
      (fun cost => cost ^ (4 / 3 : ℝ)) := by
  apply (deficit_remainder_isBigO hF heta hi hij).neg_left.congr_left
  intro cost
  unfold PairSmallCostAsymptotic.deficit
  ring

end Switching.PairSharpSmallCost
end
