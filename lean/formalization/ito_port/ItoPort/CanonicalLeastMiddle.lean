import ItoPort.CanonicalMiddleRegularity

/-!
# The actual canonical least middle candidate (Lemma 5.1)

This packages the actual least scale-majorant, its one continuation interval,
and the regularity of its state-space lift using one common interval witness.
Every field of `Specification` is obtained from model parameters, outer-pair
activity, and the nonpositive left-pair value gap. In particular no desired
majorant, contact geometry, generator identity, or regularity is assumed.

The supplement's scalar height-test algorithm and algorithmic root uniqueness
are separate from this existence and characterization theorem.
-/

noncomputable section
namespace ItoPort.CanonicalLeastMiddle
open Switching Set Filter
open scoped Topology

/-- A single witness for the literal canonical middle function, shared by
all contact, harmonic-flux, and verification conclusions. -/
structure Specification {F : ℝ} (hF : 1 < F) (eta cost r i j : ℝ) where
  tie : ℝ
  geometry : CanonicalObstacleShape.Geometry F eta cost r i j tie
  D : CanonicalMiddleRegularity.IntervalData F eta cost r i j
    (CanonicalMajorantExistence.majorant hF eta cost r i j)
  k : ℝ
  k_eq_neg_slope : k = -D.slope
  gamma_lt : D.gamma < min tie (PairArea.peak eta i j)
  beta_gt : max tie (PairArea.peak eta r i) < D.beta
  middle_mean_lt : PairCost.meanReward eta i < PairPremiumRegularity.value F cost r j eta
  majorant_least : IsLeast
    (LeastConcaveMajorant.Majorants (CanonicalScaleShape.scaled hF eta cost r i j))
    (CanonicalMajorantExistence.majorant hF eta cost r i j)
  middle_dominates : ∀ y, 0 < y → CanonicalObstacleShape.obstacle F eta cost r j y ≤
    CanonicalMiddleRegularity.middle hF eta cost r i j y
  middle_noncontact : ∀ y, 0 < y →
    (CanonicalObstacleShape.obstacle F eta cost r j y <
      CanonicalMiddleRegularity.middle hF eta cost r i j y ↔ D.gamma < y ∧ y < D.beta)
  left_contact : ∀ y, 0 < y → y ≤ D.gamma →
    CanonicalMiddleRegularity.middle hF eta cost r i j y =
      CanonicalObstacleShape.upper F eta cost r j y - cost
  right_contact : ∀ y, 0 < y → D.beta ≤ y →
    CanonicalMiddleRegularity.middle hF eta cost r i j y =
      CanonicalObstacleShape.lower F eta cost r j y - cost
  interior_flux : ∀ y, D.gamma < y → y < D.beta →
    GreenPoisson.flux F y * deriv (CanonicalMiddleRegularity.middle hF eta cost r i j) y =
      (PairPremiumRegularity.value F cost r j eta - PairCost.meanReward eta i) *
        GreenPoisson.cumulative F y - i ^ 2 * GreenPoisson.flux F y / 2 - k
  interior_generator : ∀ y, D.gamma < y → y < D.beta →
    GeneratorIdentity.generator F (CanonicalMiddleRegularity.middle hF eta cost r i j) y +
      GeneratorIdentity.reward eta i y = PairPremiumRegularity.value F cost r j eta
  left_equation : 0 < D.gamma → k = CanonicalObstacleShape.increment F eta i j D.gamma
  entrance_equation : D.gamma = 0 → k = 0
  right_equation : PairArea.curve F eta r i D.beta = PairPremiumRegularity.value F cost r j eta - k
  k_nonneg : 0 ≤ k
  k_pos_of_gamma_pos : 0 < D.gamma → 0 < k
  certificate : CanonicalMiddleRegularity.Certificate F eta i
    (PairPremiumRegularity.value F cost r j eta) (CanonicalMiddleRegularity.middle hF eta cost r i j)
  certificate_knots : certificate.knots = {D.gamma, D.beta}

namespace Specification
variable {F eta cost r i j : ℝ} {hF : 1 < F} (W : Specification hF eta cost r i j)

def gamma : ℝ := W.D.gamma
def beta : ℝ := W.D.beta

theorem gamma_nonneg : 0 ≤ W.gamma := W.D.gamma_nonneg
theorem gamma_lt_beta : W.gamma < W.beta := W.D.gamma_lt_beta
theorem tie_pos : 0 < W.tie := W.D.gamma_nonneg.trans_lt (W.gamma_lt.trans_le (min_le_left _ _))
theorem beta_pos : 0 < W.beta := W.D.gamma_nonneg.trans_lt W.D.gamma_lt_beta

/-- Global Lipschitz continuity holds on the whole positive state space;
no continuity of the chosen zero extension at zero is asserted. -/
theorem lipschitz : LipschitzOnWith ⟨W.certificate.slopeConstant, W.certificate.slope_nonneg⟩
    (CanonicalMiddleRegularity.middle hF eta cost r i j) (Ioi 0) := W.certificate.lipschitz

include W in
/-- The actual middle candidate is least among all lifts of concave scale
majorants of the same transformed obstacle. -/
theorem least_lift {V : ℝ → ℝ} (hV : ConcaveOn ℝ univ V)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ V y)
    {y : ℝ} (hy : 0 < y) :
    CanonicalMiddleRegularity.middle hF eta cost r i j y ≤
      CanonicalObstacleShape.particular F eta (PairPremiumRegularity.value F cost r j eta) i y +
        V (ContactArea.E F y) := by
  rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy,
    CanonicalMiddleRegularity.lift]
  exact add_le_add le_rfl (W.majorant_least.2 ⟨hV, hdom⟩ (ContactArea.E F y))
end Specification

/-- Literal Lemma 5.1 existence and its shared-witness characterization.
The hypotheses mention only actual model and pair-value data. -/
theorem exists_specification {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    Nonempty (Specification hF eta cost r i j) := by
  obtain ⟨z, hG, gamma, beta, m, c, hg0, hg, hb, hgb, hnon, haff⟩ :=
    CanonicalContactGeometry.exists_canonical_interval hF hc hr hri hij hactive hgap
  let D : CanonicalMiddleRegularity.IntervalData F eta cost r i j
      (CanonicalMajorantExistence.majorant hF eta cost r i j) :=
    ⟨gamma, beta, m, c, hg0, hgb, hnon, haff⟩
  obtain ⟨R, hR⟩ := CanonicalMiddleRegularity.exists_regularity_of_interval
    hF hc hr hri hij hactive hgap hG D hg hb
  have hgz : D.gamma < z := hg.trans_le (min_le_left _ _)
  have hzb : z < D.beta := (le_max_left _ _).trans_lt hb
  have hz : 0 < z := D.gamma_nonneg.trans_lt hgz
  have hC := CanonicalMajorantExistence.majorant_concave hF hc hr hri hij hactive hgap
  have hCc := CanonicalMajorantExistence.majorant_continuous hF hc hr hri hij hactive hgap
  have hdom := CanonicalMajorantExistence.le_majorant hF hc hr hri hij hactive hgap
  have hbound := CanonicalMajorantExistence.majorant_left_bounded hF hc hr hri hij hactive hgap
  have hends := CanonicalMiddleRegularity.lift_endpoint_slopes D hF hc hr (hri.trans hij)
    hactive hG hz hgz hzb hC hCc hdom
  have hkleft : 0 < D.gamma → -D.slope = CanonicalObstacleShape.increment F eta i j D.gamma := by
    intro hgp
    rw [hends.1 hgp, CanonicalObstacleShape.leftSlope, neg_neg]
  have hkzero : D.gamma = 0 → -D.slope = 0 := by
    intro he
    rw [CanonicalMiddleRegularity.slope_zero_of_gamma_zero D hF he hbound, neg_zero]
  have hkpos : 0 < D.gamma → 0 < -D.slope := by
    intro hgp
    rw [hkleft hgp, CanonicalObstacleShape.increment]
    apply sub_pos.mpr
    rw [← PairArea.curve_zero F eta i j]
    exact PairArea.curve_strictMonoOn hF hactive.1 hij (by linarith)
      ⟨le_rfl, (PairArea.peak_pos hactive.1 (by linarith : 0 < (i + j) / 2)).le⟩
      ⟨hgp.le, (hg.trans_le (min_le_right _ _)).le⟩ hgp
  refine ⟨{
    tie := z
    geometry := hG
    D := D
    k := -D.slope
    k_eq_neg_slope := rfl
    gamma_lt := hg
    beta_gt := hb
    middle_mean_lt := CanonicalDeletionSetup.middle_mean_lt_outer_value hF hc hr hri hactive hgap
    majorant_least := CanonicalMajorantExistence.majorant_isLeast hF hc hr hri hij hactive hgap
    middle_dominates := ?_
    middle_noncontact := ?_
    left_contact := ?_
    right_contact := ?_
    interior_flux := ?_
    interior_generator := ?_
    left_equation := hkleft
    entrance_equation := hkzero
    right_equation := ?_
    k_nonneg := ?_
    k_pos_of_gamma_pos := hkpos
    certificate := R
    certificate_knots := hR
  }⟩
  · intro y hy
    have hd := hdom (ContactArea.E F y)
    simp only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hy] at hd
    rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy,
      CanonicalMiddleRegularity.lift]
    unfold CanonicalObstacleShape.transformed at hd
    linarith
  · intro y hy
    rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy,
      CanonicalMiddleRegularity.lift]
    have he := D.noncontact y hy
    unfold CanonicalObstacleShape.transformed at he
    constructor
    · intro hh
      exact he.mp (by linarith)
    · intro hh
      have := he.mpr hh
      linarith
  · intro y hy hgy
    rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy]
    exact CanonicalMiddleRegularity.lift_eq_left D hF hG hgz hdom hy hgy
  · intro y hy hby
    rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hy]
    exact CanonicalMiddleRegularity.lift_eq_right D hF hG hzb hdom hy hby
  · intro y hgy hyb
    have hy : 0 < y := D.gamma_nonneg.trans_lt hgy
    rw [(CanonicalMiddleRegularity.middle_eventuallyEq hF eta cost r i j hy).deriv_eq,
      (CanonicalMiddleRegularity.lift_hasDerivAt_interior D hF hy hgy hyb).deriv]
    have he := CIRRatio.gamma_cumulative_div_flux hF hy
    change GreenPoisson.cumulative F y / GreenPoisson.flux F y = ThetaKernel.theta F y at he
    unfold CanonicalMiddleRegularity.interiorSlope ActivePairBias.entranceSlope
    rw [← he]
    field_simp [(GreenPoisson.flux_pos hF hy).ne']
    ring
  · intro y hgy hyb
    have hy : 0 < y := D.gamma_nonneg.trans_lt hgy
    have he := CanonicalMiddleRegularity.middle_eventuallyEq hF eta cost r i j hy
    simp only [GeneratorIdentity.generator, he.deriv_eq, he.deriv.deriv_eq]
    have hh := CanonicalMiddleRegularity.lift_generator_branches D hF hc hr (hri.trans hij)
      hactive hG hgz hzb hdom hy hgy.ne' hyb.ne
    rw [ite_eq_right (not_lt.mpr hgy.le), ite_eq_left hyb] at hh
    change GeneratorIdentity.generator F _ y + _ = _
    linarith
  · have hh := hends.2
    unfold CanonicalObstacleShape.rightSlope at hh
    linarith
  · rcases D.gamma_nonneg.eq_or_lt with he | hp
    · rw [hkzero he.symm]
    · exact (hkpos hp).le

end ItoPort.CanonicalLeastMiddle
