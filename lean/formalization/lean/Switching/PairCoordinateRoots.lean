import Switching.PairDeficitScale
import Switching.LocalWeightTaylor
import Switching.PairQuadraticCoordinate

/-!
# Identification of the actual pair roots in a quadratic coordinate

A continuous increasing local coordinate satisfying the exact quadratic
deficit identity determines the actual canonical roots. The root identity
is proved from the strict monotonicity of the two branches of the actual
pair curve, rather than imposed on the coordinate. All claims are eventual
as the positive switching cost tends to zero.
-/

noncomputable section
namespace Switching.PairCoordinateRoots
open Set Filter
open scoped Topology

/-- The only coordinate inputs concern its local geometry and exact deficit.
Positivity of the coordinate values is derived from continuity at the positive peak. -/
theorem eventually_canonical_roots_eq_of_coordinate {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) {x : ℝ → ℝ}
    (hx0 : x 0 = PairArea.peak eta i j) (hxc : ContinuousAt x 0)
    (hmono : ∃ r : ℝ, 0 < r ∧ StrictMonoOn x (Icc (-r) r))
    (hquadratic : ∀ᶠ t in 𝓝 (0 : ℝ),
      PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j (x t) =
        (PairCurveSmooth.peakCurvature F eta i j / 2) * t ^ 2) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      GeneralPairActiveRoots.lower F eta i j cost = x (-PairDeficitScale.amplitude F eta i j cost) ∧
      GeneralPairActiveRoots.upper F eta i j cost = x (PairDeficitScale.amplitude F eta i j cost) := by
  obtain ⟨r, hr, hmono⟩ := hmono
  have hm := PairCurveSmooth.midpoint_pos hi hij
  have hp := PairArea.peak_pos heta hm
  have hapos := PairDeficitScale.eventually_amplitude_pos hF heta hi hij
  have hat := PairDeficitScale.amplitude_tendsto_zero hF heta hi hij
  have hnat : Tendsto (fun cost => -PairDeficitScale.amplitude F eta i j cost)
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := by simpa only [neg_zero] using hat.neg
  have hxpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < x t :=
    hxc.eventually (eventually_gt_nhds (by simpa only [hx0] using hp))
  filter_upwards [hapos, hat.eventually (eventually_lt_nhds hr),
    hnat.eventually hxpos, hat.eventually hquadratic, hnat.eventually hquadratic,
    PairDeficitScale.eventually_deficit_eq hF heta hi hij,
    GeneralPairActiveRoots.eventually_band hF heta hi hij]
      with cost ha har hxl hqu hql hD hb
  have ham : PairDeficitScale.amplitude F eta i j cost ∈ Icc (-r) r :=
    ⟨by linarith, har.le⟩
  have hnam : -PairDeficitScale.amplitude F eta i j cost ∈ Icc (-r) r :=
    ⟨by linarith, by linarith⟩
  have hzero : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hxlpeak : x (-PairDeficitScale.amplitude F eta i j cost) < PairArea.peak eta i j := by
    rw [← hx0]
    exact hmono hnam hzero (neg_neg_of_pos ha)
  have hxupeek : PairArea.peak eta i j < x (PairDeficitScale.amplitude F eta i j cost) := by
    rw [← hx0]
    exact hmono hzero ham ha
  have hD' : PairArea.curve F eta i j (PairArea.peak eta i j) -
      GeneralPairActiveRoots.value F eta i j cost =
        (PairCurveSmooth.peakCurvature F eta i j / 2) *
          PairDeficitScale.amplitude F eta i j cost ^ 2 := hD
  have hleq : PairArea.curve F eta i j (x (-PairDeficitScale.amplitude F eta i j cost)) =
      GeneralPairActiveRoots.value F eta i j cost := by
    rw [neg_sq] at hql
    linarith
  have hueq : PairArea.curve F eta i j (x (PairDeficitScale.amplitude F eta i j cost)) =
      GeneralPairActiveRoots.value F eta i j cost := by linarith
  constructor
  · exact (PairArea.curve_strictMonoOn hF heta hij hm).injOn
      ⟨hb.lower_pos.le, hb.lower_lt_peak.le⟩ ⟨hxl.le, hxlpeak.le⟩
      (hb.lower_root.trans hleq.symm)
  · exact (PairArea.curve_strictAntiOn hF heta hij hm).injOn
      hb.peak_lt_upper.le hxupeek.le (hb.upper_root.trans hueq.symm)

/-- The actual roots have a quadratic location remainder whenever the local
coordinate is C2 with derivative one. The coefficient is proved to exist. -/
theorem exists_canonical_root_remainder_bound_of_coordinate {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) {x : ℝ → ℝ}
    (hx0 : x 0 = PairArea.peak eta i j) (hxc : ContDiffAt ℝ 2 x 0)
    (hxd : deriv x 0 = 1)
    (hmono : ∃ r : ℝ, 0 < r ∧ StrictMonoOn x (Icc (-r) r))
    (hquadratic : ∀ᶠ t in 𝓝 (0 : ℝ),
      PairArea.curve F eta i j (PairArea.peak eta i j) - PairArea.curve F eta i j (x t) =
        (PairCurveSmooth.peakCurvature F eta i j / 2) * t ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      |GeneralPairActiveRoots.lower F eta i j cost -
        (PairArea.peak eta i j - PairDeficitScale.amplitude F eta i j cost)| ≤
          C * PairDeficitScale.amplitude F eta i j cost ^ 2 ∧
      |GeneralPairActiveRoots.upper F eta i j cost -
        (PairArea.peak eta i j + PairDeficitScale.amplitude F eta i j cost)| ≤
          C * PairDeficitScale.amplitude F eta i j cost ^ 2 := by
  obtain ⟨r, C, hr, hC, _, hbound⟩ := LocalWeightTaylor.exists_quadratic_taylor_bound hxc
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_canonical_roots_eq_of_coordinate hF heta hi hij hx0
    hxc.continuousAt hmono hquadratic, PairDeficitScale.eventually_amplitude_pos hF heta hi hij,
    (PairDeficitScale.amplitude_tendsto_zero hF heta hi hij).eventually
      (eventually_lt_nhds hr)] with cost hroots ha har
  have hu := hbound (PairDeficitScale.amplitude F eta i j cost)
    (by simpa only [abs_of_pos ha] using har.le)
  have hl := hbound (-PairDeficitScale.amplitude F eta i j cost)
    (by simpa only [abs_neg, abs_of_pos ha] using har.le)
  rw [hx0, hxd, one_mul] at hu hl
  rw [neg_sq, sub_neg_eq_add] at hl
  constructor
  · rw [hroots.1]
    convert hl using 1
    congr 1
    ring
  · rw [hroots.2, sub_add_eq_sub_sub]
    exact hu

/-- The actual constructed CIR coordinate identifies both canonical roots.
There are no coordinate or root hypotheses in this specialization. -/
theorem eventually_canonical_roots_eq {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      GeneralPairActiveRoots.lower F eta i j cost =
        PairQuadraticCoordinate.position hF heta hi hij (-PairDeficitScale.amplitude F eta i j cost) ∧
      GeneralPairActiveRoots.upper F eta i j cost =
        PairQuadraticCoordinate.position hF heta hi hij (PairDeficitScale.amplitude F eta i j cost) := by
  apply eventually_canonical_roots_eq_of_coordinate hF heta hi hij
    (PairQuadraticCoordinate.position_zero hF heta hi hij)
    (PairQuadraticCoordinate.position_contDiffAt hF heta hi hij).continuousAt
  · obtain ⟨r, hr, _, _, hm⟩ := PairQuadraticCoordinate.position_exists_strictMonoOn_interval
      hF heta hi hij
    exact ⟨r, hr, hm⟩
  · exact PairQuadraticCoordinate.eventually_deficit_eq hF heta hi hij

/-- The actual attaining band can be written directly using the symmetric amplitude. -/
theorem eventually_band_in_coordinate {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ cost in 𝓝[>] (0 : ℝ), ActivePairHuber.Band F eta cost i j
      (GeneralPairActiveRoots.value F eta i j cost)
      (PairQuadraticCoordinate.position hF heta hi hij (-PairDeficitScale.amplitude F eta i j cost))
      (PairQuadraticCoordinate.position hF heta hi hij (PairDeficitScale.amplitude F eta i j cost)) := by
  filter_upwards [GeneralPairActiveRoots.eventually_band hF heta hi hij,
    eventually_canonical_roots_eq hF heta hi hij] with cost hb he
  rwa [he.1, he.2] at hb

/-- A common proved constant bounds both actual root-location remainders. -/
theorem exists_canonical_root_remainder_bound {F eta i j : ℝ}
    (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ cost in 𝓝[>] (0 : ℝ),
      |GeneralPairActiveRoots.lower F eta i j cost -
        (PairArea.peak eta i j - PairDeficitScale.amplitude F eta i j cost)| ≤
          C * PairDeficitScale.amplitude F eta i j cost ^ 2 ∧
      |GeneralPairActiveRoots.upper F eta i j cost -
        (PairArea.peak eta i j + PairDeficitScale.amplitude F eta i j cost)| ≤
          C * PairDeficitScale.amplitude F eta i j cost ^ 2 := by
  apply exists_canonical_root_remainder_bound_of_coordinate hF heta hi hij
    (PairQuadraticCoordinate.position_zero hF heta hi hij)
    ((PairQuadraticCoordinate.position_contDiffAt hF heta hi hij).of_le (by norm_num))
    (PairQuadraticCoordinate.position_deriv_zero hF heta hi hij)
  · obtain ⟨r, hr, _, _, hm⟩ := PairQuadraticCoordinate.position_exists_strictMonoOn_interval
      hF heta hi hij
    exact ⟨r, hr, hm⟩
  · exact PairQuadraticCoordinate.eventually_deficit_eq hF heta hi hij

end Switching.PairCoordinateRoots
