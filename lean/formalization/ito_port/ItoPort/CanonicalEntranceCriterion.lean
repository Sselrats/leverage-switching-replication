import ItoPort.CanonicalLeastMiddle

/-!
# The entrance height test for the actual canonical middle interval

The entrance value here belongs to the transformed obstacle. Its constant
contains the actual normalization `A(x) = integral from 1 to x`, and is not
identified with zero or with the entrance value of the untransformed middle
bias. The height test includes equality.
-/

noncomputable section
namespace ItoPort.CanonicalEntranceCriterion
open Switching CanonicalObstacleShape CanonicalMiddleRegularity Set Filter
open scoped Topology

/-- The actual finite entrance limit of the transformed obstacle. -/
def obstacleEntrance (F eta cost r i j : ℝ) : ℝ :=
  obstacle F eta cost r j 0 -
    (PairPremiumRegularity.value F cost r j eta - PairCost.meanReward eta i) *
      ∫ y in (1 : ℝ)..0, ThetaKernel.theta F y

theorem transformed_tendsto_entrance {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Tendsto (transformed F eta cost r i j) (𝓝[>] (0 : ℝ))
      (𝓝 (obstacleEntrance F eta cost r i j)) :=
  CanonicalObstacleLimits.transformed_tendsto_zero hF hc hr hrj hactive

/-- A strictly decreasing entrance branch lies strictly below its finite
entrance limit at each positive point of that branch. -/
theorem lt_limit_of_strictAntiOn {f : ℝ → ℝ} {b L x : ℝ}
    (hf : StrictAntiOn f (Ioo 0 b)) (hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hx : x ∈ Ioo 0 b) : f x < L := by
  have hm : x / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hbound : f (x / 2) ≤ L := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hm.1).filter_mono nhdsWithin_le_nhds] with y hy hym
    exact (hf ⟨hy, hym.trans hm.2⟩ hm hym).le
  exact (hf hm hx (by linarith [hx.1])).trans_le hbound

/-- The actual left obstacle branch is strictly decreasing all the way from
the entrance up to the left shape endpoint. -/
theorem transformed_left_strictAnti {F eta cost r i j z : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : Geometry F eta cost r i j z) :
    StrictAntiOn (transformed F eta cost r i j) (Ioo 0 (min z (PairArea.peak eta i j))) := by
  have hm : 0 < (i + j) / 2 := by linarith
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    ((transformed_continuousOn (i := i) hF hc hr (hri.trans hij) hactive).mono
      (fun _ hx => hx.1))
  intro x hx
  rw [interior_Ioo] at hx
  rw [(hG.left_deriv x hx.1 (hx.2.trans_le (min_le_left _ _))).deriv]
  apply div_neg_of_neg_of_pos _ (GreenPoisson.flux_pos hF hx.1)
  have hK : 0 < increment F eta i j x := by
    unfold increment
    rw [← PairArea.curve_zero F eta i j]
    exact sub_pos.mpr (PairArea.curve_strictMonoOn hF hactive.1 hij hm
      ⟨le_rfl, (PairArea.peak_pos hactive.1 hm).le⟩
      ⟨hx.1.le, (hx.2.trans_le (min_le_right _ _)).le⟩ hx.1)
  exact neg_neg_of_pos hK

/-- Affinity on the genuine continuation interval extends to every positive
endpoint by continuity. This also handles the upper endpoint when gamma=0. -/
theorem affine_closed {F eta cost r i j : ℝ} {C : ℝ → ℝ}
    (D : IntervalData F eta cost r i j C) (hF : 1 < F) (hC : Continuous C) :
    EqOn (fun x => C (ContactArea.E F x))
      (fun x => D.slope * ContactArea.E F x + D.intercept)
      (Ioi 0 ∩ Icc D.gamma D.beta) := by
  apply (show EqOn _ _ (Ioo D.gamma D.beta) from fun x hx =>
    D.affine x (D.gamma_nonneg.trans_lt hx.1) hx.1 hx.2).of_subset_closure
  · exact (hC.comp_continuousOn (CIRScaleCoordinate.E_continuousOn hF)).mono inter_subset_left
  · exact ((CIRScaleCoordinate.E_continuousOn hF).const_mul D.slope |>.add continuousOn_const).mono
      inter_subset_left
  · intro x hx
    exact ⟨D.gamma_nonneg.trans_lt hx.1, hx.1.le, hx.2.le⟩
  · rw [closure_Ioo D.gamma_lt_beta.ne]
    exact inter_subset_right

section Actual
variable {F eta cost r i j : ℝ} {hF : 1 < F}
variable (W : CanonicalLeastMiddle.Specification hF eta cost r i j)
local notation "C" => CanonicalMajorantExistence.majorant hF eta cost r i j
local notation "v" => transformed F eta cost r i j
local notation "g" => PairPremiumRegularity.value F cost r j eta

/-- Endpoint contact follows directly from the literal noncontact set. -/
theorem contact_of_not_interior {x : ℝ} (hx : 0 < x)
    (hout : ¬ (W.D.gamma < x ∧ x < W.D.beta)) : C (ContactArea.E F x) = v x := by
  apply le_antisymm
  · exact le_of_not_gt (fun hh => hout ((W.D.noncontact x hx).mp hh))
  · simpa only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hx] using
      W.majorant_least.1.2 (ContactArea.E F x)

/-- The actual positive left contact height is strictly below the entrance
height; the comparison uses the actual obstacle and its normalized limit. -/
theorem left_contact_below_entrance
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) (hgamma : 0 < W.D.gamma) :
    v W.D.gamma < obstacleEntrance F eta cost r i j :=
  lt_limit_of_strictAntiOn (transformed_left_strictAnti hF hc hr hri hij hactive W.geometry)
    (transformed_tendsto_entrance hF hc hr (hri.trans hij) hactive) ⟨hgamma, W.gamma_lt⟩

/-- When gamma is zero, the actual horizontal majorant's endpoint height
is at least the finite entrance limit. -/
theorem height_test_of_gamma_zero
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta - g ≤ 0)
    (hgamma : W.D.gamma = 0) : obstacleEntrance F eta cost r i j ≤ v W.D.beta := by
  have hm : W.D.slope = 0 := by
    have hk := W.entrance_equation hgamma
    rw [W.k_eq_neg_slope] at hk
    linarith
  have hCc := CanonicalMajorantExistence.majorant_continuous hF hc hr hri hij hactive hgap
  have hbeta : 0 < W.D.beta := W.D.gamma_nonneg.trans_lt W.D.gamma_lt_beta
  have he := affine_closed W.D hF hCc ⟨hbeta, W.D.gamma_lt_beta.le, le_rfl⟩
  dsimp only at he
  have hcβ := contact_of_not_interior W hbeta (by simp)
  rw [hm, zero_mul, zero_add, hcβ] at he
  apply le_of_tendsto (transformed_tendsto_entrance (i := i) hF hc hr (hri.trans hij) hactive)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hbeta).filter_mono nhdsWithin_le_nhds] with x hx hxb
  have hx0 : 0 < x := hx
  have ha := W.D.affine x hx0 (by simpa only [hgamma] using hx0) hxb
  have hd : v x ≤ C (ContactArea.E F x) := by
    simpa only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hx] using
      W.majorant_least.1.2 (ContactArea.E F x)
  rw [hm, zero_mul, zero_add] at ha
  linarith

/-- A right-branch root passing the height test forces the genuine entrance
case. In particular, equality in the height test is included. -/
theorem gamma_zero_of_height_test
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta - g ≤ 0)
    {beta0 : ℝ} (hR : max W.tie (PairArea.peak eta r i) < beta0)
    (hroot : PairArea.curve F eta r i beta0 = g)
    (hheight : obstacleEntrance F eta cost r i j ≤ v beta0) : W.D.gamma = 0 := by
  by_contra hn
  have hg : 0 < W.D.gamma := lt_of_le_of_ne W.D.gamma_nonneg (Ne.symm hn)
  have hk := W.k_pos_of_gamma_pos hg
  have hm : W.D.slope < 0 := by rw [W.k_eq_neg_slope] at hk; linarith
  have hbpeak : PairArea.peak eta r i < beta0 := (le_max_right _ _).trans_lt hR
  have hpeakβ : PairArea.peak eta r i < W.D.beta := (le_max_right _ _).trans_lt W.beta_gt
  have hanti := (PairArea.curve_strictAntiOn hF hactive.1 hri
    (by linarith : 0 < (r + i) / 2)).antitoneOn
  have hbb : beta0 < W.D.beta := by
    by_contra hnot
    have hh := hanti hpeakβ.le hbpeak.le (le_of_not_gt hnot)
    rw [hroot, W.right_equation] at hh
    linarith
  have hgb : W.D.gamma < beta0 :=
    (W.gamma_lt.trans_le (min_le_left _ _)).trans ((le_max_left _ _).trans_lt hR)
  have hb0 : 0 < beta0 := hg.trans hgb
  have hCc := CanonicalMajorantExistence.majorant_continuous hF hc hr hri hij hactive hgap
  have hleft := affine_closed W.D hF hCc ⟨hg, le_rfl, W.D.gamma_lt_beta.le⟩
  dsimp only at hleft
  have hmid := W.D.affine beta0 hb0 hgb hbb
  have hE := CIRScaleCoordinate.E_strictMonoOn hF hg hb0 hgb
  have hCstrict : C (ContactArea.E F beta0) < C (ContactArea.E F W.D.gamma) := by
    rw [hleft, hmid]
    linarith [mul_lt_mul_of_neg_left hE hm]
  have hcγ := contact_of_not_interior W hg (by simp)
  have hdom : v beta0 ≤ C (ContactArea.E F beta0) := by
    simpa only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hb0] using
      W.majorant_least.1.2 (ContactArea.E F beta0)
  have hvγ := left_contact_below_entrance W hc hr hri hij hactive hg
  rw [hcγ] at hCstrict
  linarith

/-- The exact entrance criterion in the supplement, with its actual height
normalization and a non-strict comparison at the entrance. -/
theorem gamma_zero_iff_height_test
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta - g ≤ 0) :
    W.D.gamma = 0 ↔ ∃ beta0 : ℝ, max W.tie (PairArea.peak eta r i) < beta0 ∧
      PairArea.curve F eta r i beta0 = g ∧ obstacleEntrance F eta cost r i j ≤ v beta0 := by
  constructor
  · intro hg
    refine ⟨W.D.beta, W.beta_gt, ?_, height_test_of_gamma_zero W hc hr hri hij hactive hgap hg⟩
    simpa only [W.entrance_equation hg, sub_zero] using W.right_equation
  · rintro ⟨beta0, hR, hroot, hheight⟩
    exact gamma_zero_of_height_test W hc hr hri hij hactive hgap hR hroot hheight

/-- The horizontal entrance construction in scale coordinates. -/
def horizontalMajorant (f : ℝ → ℝ) (b y : ℝ) : ℝ :=
  if y ≤ b then f b else f y

/-- The right-branch root is unique and coincides with the actual upper
contact endpoint in the entrance case. -/
theorem right_root_eq_beta_of_gamma_zero
    (hr : 0 ≤ r) (hri : r < i)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgamma : W.D.gamma = 0) {beta0 : ℝ}
    (hR : max W.tie (PairArea.peak eta r i) < beta0)
    (hroot : PairArea.curve F eta r i beta0 = g) : beta0 = W.D.beta := by
  have hanti := PairArea.curve_strictAntiOn hF hactive.1 hri (by linarith : 0 < (r + i) / 2)
  apply hanti.injOn ((le_max_right _ _).trans hR.le) ((le_max_right _ _).trans W.beta_gt.le)
  rw [hroot, W.right_equation, W.entrance_equation hgamma, sub_zero]

/-- The actual least majorant is precisely horizontal before its entrance
case endpoint and agrees with the obstacle thereafter. -/
theorem majorant_eq_horizontal_of_gamma_zero
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta - g ≤ 0)
    (hgamma : W.D.gamma = 0) :
    C = horizontalMajorant (CanonicalScaleShape.scaled hF eta cost r i j) (ContactArea.E F W.D.beta) := by
  have hm : W.D.slope = 0 := by
    have hk := W.entrance_equation hgamma
    rw [W.k_eq_neg_slope] at hk
    linarith
  have hbeta : 0 < W.D.beta := W.D.gamma_nonneg.trans_lt W.D.gamma_lt_beta
  have hCc := CanonicalMajorantExistence.majorant_continuous hF hc hr hri hij hactive hgap
  have hcontact := contact_of_not_interior W hbeta (by simp)
  have he := affine_closed W.D hF hCc ⟨hbeta, W.D.gamma_lt_beta.le, le_rfl⟩
  dsimp only at he
  have hvβ : v W.D.beta = W.D.intercept := by
    simpa only [hm, zero_mul, zero_add, hcontact] using he
  funext y
  have hx := CIRScaleCoordinate.inverse_pos hF y
  by_cases hy : y ≤ ContactArea.E F W.D.beta
  · have hxb : CIRScaleCoordinate.inverse hF y ≤ W.D.beta := by
      simpa only [CIRScaleCoordinate.inverse_E hF hbeta] using
        (CIRScaleCoordinate.inverse_strictMono hF).monotone hy
    have hγx : W.D.gamma ≤ CIRScaleCoordinate.inverse hF y := by
      simpa only [hgamma] using hx.le
    have he' := affine_closed W.D hF hCc ⟨hx, hγx, hxb⟩
    dsimp only at he'
    simp only [CIRScaleCoordinate.E_inverse, hm, zero_mul, zero_add] at he'
    simpa only [horizontalMajorant, ite_eq_left hy, CanonicalScaleShape.scaled,
      CIRScaleCoordinate.inverse_E hF hbeta, hvβ] using he'
  · have hbx : W.D.beta < CIRScaleCoordinate.inverse hF y := by
      simpa only [CIRScaleCoordinate.inverse_E hF hbeta] using
        CIRScaleCoordinate.inverse_strictMono hF (lt_of_not_ge hy)
    have he' := contact_of_not_interior W hx (fun hn => (not_lt_of_ge hbx.le) hn.2)
    simpa only [horizontalMajorant, ite_eq_right hy, CanonicalScaleShape.scaled,
      CIRScaleCoordinate.E_inverse] using he'

/-- A passing height test yields the literal pasted least majorant, including
all majorization and concavity properties; these are conclusions. -/
theorem horizontal_isLeast_of_height_test
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta - g ≤ 0)
    {beta0 : ℝ} (hR : max W.tie (PairArea.peak eta r i) < beta0)
    (hroot : PairArea.curve F eta r i beta0 = g)
    (hheight : obstacleEntrance F eta cost r i j ≤ v beta0) :
    IsLeast (LeastConcaveMajorant.Majorants (CanonicalScaleShape.scaled hF eta cost r i j))
      (horizontalMajorant (CanonicalScaleShape.scaled hF eta cost r i j) (ContactArea.E F beta0)) := by
  have hg := gamma_zero_of_height_test W hc hr hri hij hactive hgap hR hroot hheight
  have he := right_root_eq_beta_of_gamma_zero W hr hri hactive hg hR hroot
  rw [he, ← majorant_eq_horizontal_of_gamma_zero W hc hr hri hij hactive hgap hg]
  exact W.majorant_least

/-- In particular the actual obstacle on the whole left side lies below the
proposed horizontal height. This is derived, not required by the test. -/
theorem obstacle_le_height_on_left
    (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta - g ≤ 0)
    {beta0 : ℝ} (hR : max W.tie (PairArea.peak eta r i) < beta0)
    (hroot : PairArea.curve F eta r i beta0 = g)
    (hheight : obstacleEntrance F eta cost r i j ≤ v beta0)
    {x : ℝ} (hx : 0 < x) (hxb : x ≤ beta0) : v x ≤ v beta0 := by
  have hbeta : 0 < beta0 := hx.trans_le hxb
  have hle := (horizontal_isLeast_of_height_test W hc hr hri hij hactive hgap hR hroot hheight).1.2
    (ContactArea.E F x)
  have hE := (CIRScaleCoordinate.E_strictMonoOn hF).monotoneOn hx hbeta hxb
  simpa only [horizontalMajorant, ite_eq_left hE, CanonicalScaleShape.scaled,
    CIRScaleCoordinate.inverse_E hF hx, CIRScaleCoordinate.inverse_E hF hbeta] using hle

end Actual
/-- Parameter-only existence of one actual canonical specification together
with the exact entrance criterion; no endpoint or candidate is postulated. -/
theorem exists_specification_with_criterion {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hgap : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    ∃ W : CanonicalLeastMiddle.Specification hF eta cost r i j,
      W.D.gamma = 0 ↔ ∃ beta0 : ℝ, max W.tie (PairArea.peak eta r i) < beta0 ∧
        PairArea.curve F eta r i beta0 = PairPremiumRegularity.value F cost r j eta ∧
        obstacleEntrance F eta cost r i j ≤ transformed F eta cost r i j beta0 := by
  obtain ⟨W⟩ := CanonicalLeastMiddle.exists_specification hF hc hr hri hij hactive hgap
  exact ⟨W, gamma_zero_iff_height_test W hc hr hri hij hactive hgap⟩

end ItoPort.CanonicalEntranceCriterion
