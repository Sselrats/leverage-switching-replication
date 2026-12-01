import Switching.LocalQuadraticCoordinate
import Switching.PairDeficitFactor

/-!
# The actual pair curve in a smooth quadratic coordinate

The density-integral deficit factor and the inverse function theorem give
an actual C3 state coordinate near the pair peak. In this coordinate the
curve deficit is exactly quadratic. The reciprocal-flux change-of-variable
weight is C2. All conclusions are local analytic statements.
-/

noncomputable section
namespace Switching.PairQuadraticCoordinate
open Set Filter
open scoped Topology

variable {F eta i j : ℝ}

def position (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) : ℝ → ℝ :=
  fun t => PairArea.peak eta i j + LocalQuadraticCoordinate.inverse
    (PairDeficitFactor.factor_contDiffAt heta hi hij F)
    (div_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij) (by norm_num))
    (PairDeficitFactor.factor_zero F eta i j) t

theorem position_zero (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    position hF heta hi hij 0 = PairArea.peak eta i j := by
  simp only [position, LocalQuadraticCoordinate.inverse_zero, add_zero]

theorem position_contDiffAt (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ContDiffAt ℝ 3 (position hF heta hi hij) 0 :=
  contDiffAt_const.add (LocalQuadraticCoordinate.inverse_contDiffAt _ _ _)

theorem position_hasDerivAt_zero (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) : HasDerivAt (position hF heta hi hij) 1 0 := by
  exact (LocalQuadraticCoordinate.inverse_hasDerivAt_zero _ _ _).const_add _

theorem position_deriv_zero (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    deriv (position hF heta hi hij) 0 = 1 :=
  (position_hasDerivAt_zero hF heta hi hij).deriv

theorem position_tendsto_peak (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    Tendsto (position hF heta hi hij) (𝓝 0) (𝓝 (PairArea.peak eta i j)) := by
  simpa only [position_zero] using (position_contDiffAt hF heta hi hij).continuousAt.tendsto

theorem position_eventually_pos (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < position hF heta hi hij t :=
  (position_tendsto_peak hF heta hi hij).eventually
    (eventually_gt_nhds (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)))

/-- The exact factorization and the actual inverse give the exact quadratic
curve identity; no asymptotic equality or remainder hypothesis is used. -/
theorem eventually_deficit_eq (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      PairArea.curve F eta i j (PairArea.peak eta i j) -
        PairArea.curve F eta i j (position hF heta hi hij t) =
          (PairCurveSmooth.peakCurvature F eta i j / 2) * t ^ 2 := by
  let hH := PairDeficitFactor.factor_contDiffAt heta hi hij F
  let ha := div_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij) (by norm_num : (0 : ℝ) < 2)
  let h0 := PairDeficitFactor.factor_zero F eta i j
  filter_upwards [(LocalQuadraticCoordinate.inverse_tendsto_zero hH ha h0).eventually
    (PairDeficitFactor.deficit_eventually_eq_sq_mul_factor hF heta hi hij),
    LocalQuadraticCoordinate.eventually_inverse_sq hH ha h0] with t hfactor hsquare
  exact hfactor.trans hsquare

theorem position_exists_strictMonoOn_interval (hF : 1 < F) (heta : 0 < eta)
    (hi : 0 ≤ i) (hij : i < j) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 3 (position hF heta hi hij) (Icc (-r) r) ∧
      (∀ t ∈ Icc (-r) r, 0 < deriv (position hF heta hi hij) t) ∧
      StrictMonoOn (position hF heta hi hij) (Icc (-r) r) :=
  LocalQuadraticCoordinate.exists_strictMonoOn_interval
    (position_contDiffAt hF heta hi hij) (position_deriv_zero hF heta hi hij)

/-- The weight appearing after the state-to-quadratic-coordinate substitution. -/
def weight (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) (t : ℝ) : ℝ :=
  (PairCurveSmooth.peakCurvature F eta i j / 2) * deriv (position hF heta hi hij) t /
    GreenPoisson.flux F (position hF heta hi hij t)

theorem weight_zero (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    weight hF heta hi hij 0 = PairCurveSmooth.peakCurvature F eta i j /
      (2 * GreenPoisson.flux F (PairArea.peak eta i j)) := by
  simp only [weight, position_deriv_zero, position_zero, mul_one]
  ring

theorem weight_pos_zero (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    0 < weight hF heta hi hij 0 := by
  rw [weight_zero]
  exact div_pos (PairCurveSmooth.peakCurvature_pos hF heta hi hij)
    (mul_pos (by norm_num) (GreenPoisson.flux_pos hF
      (PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij))))

theorem weight_contDiffAt (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ContDiffAt ℝ 2 (weight hF heta hi hij) 0 := by
  have hx := position_contDiffAt hF heta hi hij
  have hp : 0 < position hF heta hi hij 0 := by
    rw [position_zero]
    exact PairArea.peak_pos heta (PairCurveSmooth.midpoint_pos hi hij)
  have hf : ContDiffAt ℝ 2 (GreenPoisson.flux F) (position hF heta hi hij 0) :=
    (PairCurveSmooth.flux_contDiffAt F hp).of_le (by simp)
  have hq : ContDiffAt ℝ 2 (fun t => GreenPoisson.flux F (position hF heta hi hij t)) 0 :=
    hf.comp 0 (hx.of_le (by norm_num))
  exact (contDiffAt_const.mul (hx.derivWithin (by norm_num))).div hq
    (GreenPoisson.flux_pos hF hp).ne' 

/-- One positive closed radius simultaneously supports the actual curve
identity, pointwise C3/C2 regularity, and positive coordinate and weight. -/
theorem exists_local_interval (hF : 1 < F) (heta : 0 < eta) (hi : 0 ≤ i) (hij : i < j) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ Icc (-r) r,
        ContDiffAt ℝ 3 (position hF heta hi hij) t ∧
        0 < position hF heta hi hij t ∧ 0 < deriv (position hF heta hi hij) t ∧
        PairArea.curve F eta i j (PairArea.peak eta i j) -
          PairArea.curve F eta i j (position hF heta hi hij t) =
            (PairCurveSmooth.peakCurvature F eta i j / 2) * t ^ 2 ∧
        ContDiffAt ℝ 2 (weight hF heta hi hij) t ∧ 0 < weight hF heta hi hij t) ∧
      StrictMonoOn (position hF heta hi hij) (Icc (-r) r) := by
  have hx := position_contDiffAt hF heta hi hij
  have hw := weight_contDiffAt hF heta hi hij
  have hd : ContDiffAt ℝ 2 (deriv (position hF heta hi hij)) 0 := hx.derivWithin (by norm_num)
  have hdp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv (position hF heta hi hij) t :=
    hd.continuousAt.eventually (eventually_gt_nhds (by rw [position_deriv_zero]; norm_num))
  have hwp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < weight hF heta hi hij t :=
    hw.continuousAt.eventually (eventually_gt_nhds (weight_pos_zero hF heta hi hij))
  have he := (hx.eventually (by norm_num)).and ((position_eventually_pos hF heta hi hij).and
    (hdp.and ((eventually_deficit_eq hF heta hi hij).and
      ((hw.eventually (by norm_num)).and hwp))))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.mp he
  have hb {t : ℝ} (ht : t ∈ Icc (-(δ / 2)) (δ / 2)) :=
    hδb (show dist t 0 < δ by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.mpr ht).trans_lt (by linarith))
  refine ⟨δ / 2, by positivity, fun _ ht => hb ht, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hb ht).1.continuousAt.continuousWithinAt)
  intro t ht
  exact (hb (interior_subset ht)).2.2.1

end Switching.PairQuadraticCoordinate
end
