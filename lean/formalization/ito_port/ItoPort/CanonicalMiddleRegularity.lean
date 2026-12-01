import ItoPort.CanonicalObstacleShape
import ItoPort.ConcaveMajorantContact
import ItoPort.CanonicalContactGeometry
import ItoPort.AdjacentBiasGrowth
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Regularity of the canonical middle bias

The interior formulas below are differentiated from the actual scale and
Poisson primitives. In particular a bounded affine envelope at the entrance
has zero slope; no bound on the reciprocal flux at zero is assumed.
-/

noncomputable section
namespace ItoPort.CanonicalMiddleRegularity
open Set Filter Switching
open scoped Topology ContDiff

/-- State-space function obtained from an affine part of the scale envelope. -/
def affineMiddle (F eta g i m c x : ℝ) : ℝ :=
  CanonicalObstacleShape.particular F eta g i x + m * ContactArea.E F x + c

/-- Its actual derivative on the positive state space. -/
def interiorSlope (F eta g i m x : ℝ) : ℝ :=
  ActivePairBias.entranceSlope F eta i g x + m / GreenPoisson.flux F x

theorem affineMiddle_contDiffOn {F : ℝ} (hF : 1 < F) (eta g i m c : ℝ) :
    ContDiffOn ℝ ∞ (affineMiddle F eta g i m c) (Ioi 0) := by
  unfold affineMiddle CanonicalObstacleShape.particular
  exact (((contDiffOn_const.mul (ContactArea.A_contDiffOn hF)).sub
    ((contDiffOn_const.mul contDiffOn_id).div_const 2)).add
      (contDiffOn_const.mul (ContactArea.E_contDiffOn hF))).add contDiffOn_const

theorem affineMiddle_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g i m c : ℝ) :
    HasDerivAt (affineMiddle F eta g i m c) (interiorSlope F eta g i m x) x := by
  have hd := ((CanonicalObstacleShape.particular_hasDerivAt hF hx eta g i).add
    ((ContactArea.E_hasDerivAt hF hx).const_mul m)).add_const c
  have he := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at he
  convert! hd using 1
  simp only [interiorSlope, ActivePairBias.entranceSlope, he, div_eq_mul_inv]

theorem interiorSlope_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g i m : ℝ) :
    HasDerivAt (interiorSlope F eta g i m)
      ((g - PairCost.meanReward eta i) * GeneratorIdentity.thetaSlope F x -
        m * F * (1 - x) / (x * GreenPoisson.flux F x)) x := by
  have hd := (ActivePairBias.entranceSlope_hasDerivAt_pos hF hx eta i g).add
    ((hasDerivAt_const x m).div (GreenPoisson.flux_hasDerivAt hF hx)
      (GreenPoisson.flux_pos hF hx).ne')
  convert hd using 1
  · rfl
  · have he : GammaMeasure.density F x = F * GreenPoisson.flux F x / x := by
      change GammaMeasure.density F x = F * (x * GammaMeasure.density F x / F) / x
      field_simp [(ThetaKernel.parameter_pos hF).ne', hx.ne']
    rw [he]
    field_simp [(GreenPoisson.flux_pos hF hx).ne', hx.ne']
    ring

theorem interiorSlope_equation {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g i m : ℝ) :
    (1 - x) * interiorSlope F eta g i m x +
      (x / F) * deriv (interiorSlope F eta g i m) x =
      g - GeneratorIdentity.reward eta i x := by
  rw [(interiorSlope_hasDerivAt hF hx eta g i m).deriv]
  unfold interiorSlope ActivePairBias.entranceSlope GeneratorIdentity.thetaSlope
    GeneratorIdentity.reward PairCost.meanReward
  field_simp [hx.ne', (ThetaKernel.parameter_pos hF).ne', (GreenPoisson.flux_pos hF hx).ne']
  ring

theorem generator_affineMiddle {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    (eta g i m c : ℝ) :
    GeneratorIdentity.generator F (affineMiddle F eta g i m c) x =
      g - GeneratorIdentity.reward eta i x := by
  have he : deriv (affineMiddle F eta g i m c) =ᶠ[𝓝 x] interiorSlope F eta g i m := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (affineMiddle_hasDerivAt hF hy eta g i m c).deriv
  unfold GeneratorIdentity.generator
  rw [he.eq_of_nhds, he.deriv_eq]
  exact interiorSlope_equation hF hx eta g i m

/-- A genuinely bounded affine function on a left ray is constant. -/
theorem affine_slope_zero_of_left_bounded {m c A K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ y, y ≤ A → |m * y + c| ≤ K) : m = 0 := by
  by_contra hm
  have hmabs : 0 < |m| := abs_pos.mpr hm
  let d : ℝ := (2 * K + 1) / |m|
  have hd : 0 < d := div_pos (by linarith) hmabs
  have hA := hbound A le_rfl
  have hy := hbound (A - d) (by linarith)
  have hdiff : |(m * A + c) - (m * (A - d) + c)| ≤ 2 * K :=
    (abs_sub _ _).trans (by linarith)
  have he : (m * A + c) - (m * (A - d) + c) = m * d := by ring
  rw [he, abs_mul, abs_of_pos hd] at hdiff
  have hmul : |m| * d = 2 * K + 1 := by
    dsimp [d]
    field_simp [hmabs.ne']
  linarith

/-- This is the entrance case of the actual scale-envelope construction. -/
theorem envelope_affine_slope_zero {C : ℝ → ℝ} {m c b : ℝ}
    (haff : ∀ y, y < b → C y = m * y + c)
    (hbounded : ∃ A K : ℝ, 0 ≤ K ∧ ∀ y, y ≤ A → |C y| ≤ K) : m = 0 := by
  obtain ⟨A, K, hK, hbound⟩ := hbounded
  apply affine_slope_zero_of_left_bounded (A := min A (b - 1)) hK
  intro y hy
  rw [← haff y (by linarith [hy.trans (min_le_right A (b - 1))])]
  exact hbound y (hy.trans (min_le_left A (b - 1)))

/-- Once the entrance coefficient vanishes, boundedness follows from the
continuous theta slope on a compact interval including zero. -/
theorem entranceSlope_bounded {F : ℝ} (hF : 1 < F) (eta g i beta : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 ≤ x → x ≤ beta →
      |interiorSlope F eta g i 0 x| ≤ K := by
  obtain ⟨A, hA⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) beta)).bddAbove_image
    (ActivePairBias.entranceSlope_contDiff_one hF eta i g).continuous.abs.continuousOn
  refine ⟨max 0 A, le_max_left _ _, ?_⟩
  intro x hx hxb
  simp only [interiorSlope, zero_div, add_zero]
  exact (hA ⟨x, ⟨hx, hxb⟩, rfl⟩).trans (le_max_right _ _)

theorem interiorSlope_bounded {F gamma beta : ℝ} (hF : 1 < F) (hgamma : 0 < gamma)
    (eta g i m : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc gamma beta,
      |interiorSlope F eta g i m x| ≤ K := by
  have hc : ContinuousOn (interiorSlope F eta g i m) (Icc gamma beta) := by
    intro x hx
    exact (interiorSlope_hasDerivAt hF (hgamma.trans_le hx.1) eta g i m).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image hc.abs
  exact ⟨max 0 A, le_max_left _ _, fun x hx =>
    (hA ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩

/-- The literal state-space lift before its measurable zero extension. -/
def lift (F eta g i : ℝ) (C : ℝ → ℝ) (x : ℝ) : ℝ :=
  CanonicalObstacleShape.particular F eta g i x + C (ContactArea.E F x)

/-- Deterministic interval data, subsequently produced by the actual least
majorant theorem. These fields contain no regularity or generator conclusion. -/
structure IntervalData (F eta cost r i j : ℝ) (C : ℝ → ℝ) where
  gamma : ℝ
  beta : ℝ
  slope : ℝ
  intercept : ℝ
  gamma_nonneg : 0 ≤ gamma
  gamma_lt_beta : gamma < beta
  noncontact : ∀ x, 0 < x →
    (CanonicalObstacleShape.transformed F eta cost r i j x < C (ContactArea.E F x) ↔
      gamma < x ∧ x < beta)
  affine : ∀ x, 0 < x → gamma < x → x < beta →
    C (ContactArea.E F x) = slope * ContactArea.E F x + intercept

section Interval
variable {F eta cost r i j z : ℝ} {C : ℝ → ℝ}
variable (D : IntervalData F eta cost r i j C)

private theorem lift_continuousOn (hF : 1 < F) (hC : Continuous C) :
    ContinuousOn (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) (Ioi 0) :=
  (CanonicalObstacleShape.particular_continuousOn hF _ _ _).add
    (hC.comp_continuousOn (CIRScaleCoordinate.E_continuousOn hF))

private theorem lift_eq_interior {x : ℝ} (hx : 0 < x)
    (hgamma : D.gamma < x) (hbeta : x < D.beta) :
    lift F eta (PairPremiumRegularity.value F cost r j eta) i C x =
      affineMiddle F eta (PairPremiumRegularity.value F cost r j eta) i D.slope D.intercept x := by
  rw [lift, D.affine x hx hgamma hbeta, affineMiddle]
  ring

private theorem lift_eventuallyEq_interior {x : ℝ} (hx : 0 < x)
    (hgamma : D.gamma < x) (hbeta : x < D.beta) :
    lift F eta (PairPremiumRegularity.value F cost r j eta) i C =ᶠ[𝓝 x]
      affineMiddle F eta (PairPremiumRegularity.value F cost r j eta) i D.slope D.intercept := by
  filter_upwards [eventually_gt_nhds hx, eventually_gt_nhds hgamma,
    eventually_lt_nhds hbeta] with y hy hgy hyb
  exact lift_eq_interior D hy hgy hyb

/-- Smooth fit of the concave envelope supplies differentiability at contact
points, while genuine affine geometry supplies it inside the continuation set. -/
theorem lift_differentiableAt (hF : 1 < F) (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hz : 0 < z) (hgamma : D.gamma < z) (hbeta : z < D.beta)
    (hC : ConcaveOn ℝ univ C)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x := by
  by_cases hmid : D.gamma < x ∧ x < D.beta
  · exact ((affineMiddle_hasDerivAt hF hx eta _ i D.slope D.intercept).congr_of_eventuallyEq
      (lift_eventuallyEq_interior D hx hmid.1 hmid.2)).differentiableAt
  · have he : C (ContactArea.E F x) = CanonicalScaleShape.scaled hF eta cost r i j
        (ContactArea.E F x) := by
      have hn := mt (D.noncontact x hx).mp hmid
      have hs : CanonicalScaleShape.scaled hF eta cost r i j (ContactArea.E F x) =
          CanonicalObstacleShape.transformed F eta cost r i j x := by
        simp only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hx]
      exact le_antisymm (by rw [hs]; exact le_of_not_gt hn) (hdom _)
    have hne : ContactArea.E F x ≠ ContactArea.E F z := by
      intro heq
      have hxe : x = z := (CIRScaleCoordinate.E_strictMonoOn hF).injOn hx hz heq
      exact hmid (hxe ▸ ⟨hgamma, hbeta⟩)
    have hd := ConcaveMajorantContact.smooth_fit hC hdom he
      (CanonicalScaleShape.scaled_differentiableAt hF hG hz hne).hasDerivAt
    exact (CanonicalObstacleShape.particular_hasDerivAt hF hx eta _ i).differentiableAt.add
      (hd.differentiableAt.comp x (ContactArea.E_hasDerivAt hF hx).differentiableAt)

private theorem eq_deriv_of_eqOn_Icc {f g : ℝ → ℝ} {a b x : ℝ}
    (hab : a < b) (hx : x ∈ Icc a b) (he : EqOn f g (Icc a b))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv f x = deriv g x := by
  exact (uniqueDiffOn_Icc hab x hx).eq_deriv (Icc a b)
    hf.hasDerivAt.hasDerivWithinAt
    (hg.hasDerivAt.hasDerivWithinAt.congr (fun _ hy => he hy) (he hx))

private theorem lift_eq_interior_closed (hF : 1 < F) (hC : Continuous C) :
    EqOn (lift F eta (PairPremiumRegularity.value F cost r j eta) i C)
      (affineMiddle F eta (PairPremiumRegularity.value F cost r j eta) i D.slope D.intercept)
      (Ioi 0 ∩ Icc D.gamma D.beta) := by
  apply (show EqOn _ _ (Ioo D.gamma D.beta) from fun x hx =>
    lift_eq_interior D (D.gamma_nonneg.trans_lt hx.1) hx.1 hx.2).of_subset_closure
  · exact (lift_continuousOn hF hC).mono inter_subset_left
  · exact (affineMiddle_contDiffOn hF _ _ _ _ _).continuousOn.mono inter_subset_left
  · intro x hx
    exact ⟨D.gamma_nonneg.trans_lt hx.1, hx.1.le, hx.2.le⟩
  · rw [closure_Ioo D.gamma_lt_beta.ne]
    exact inter_subset_right

/-- The slope is bounded up to zero only after the actual left boundedness
of the envelope forces the harmonic coefficient to vanish. -/
theorem slope_zero_of_gamma_zero (hF : 1 < F) (hgamma : D.gamma = 0)
    (hbounded : ∃ A K : ℝ, 0 ≤ K ∧ ∀ y, y ≤ A → |C y| ≤ K) : D.slope = 0 := by
  apply envelope_affine_slope_zero (b := ContactArea.E F D.beta) (c := D.intercept) _ hbounded
  intro y hy
  have hx := CIRScaleCoordinate.inverse_pos hF y
  have hbeta : CIRScaleCoordinate.inverse hF y < D.beta := by
    have hb : 0 < D.beta := by simpa only [hgamma] using D.gamma_lt_beta
    simpa only [CIRScaleCoordinate.inverse_E hF hb] using CIRScaleCoordinate.inverse_strictMono hF hy
  simpa only [CIRScaleCoordinate.E_inverse] using
    D.affine _ hx (by simpa only [hgamma] using hx) hbeta

/-- Equality with the actual upper outer bias on the left contact set. -/
theorem lift_eq_left (hF : 1 < F) (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hgamma : D.gamma < z)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hxgamma : x ≤ D.gamma) :
    lift F eta (PairPremiumRegularity.value F cost r j eta) i C x =
      CanonicalObstacleShape.upper F eta cost r j x - cost := by
  have he : C (ContactArea.E F x) = CanonicalObstacleShape.transformed F eta cost r i j x := by
    apply le_antisymm
    · exact le_of_not_gt (fun hn => (not_lt_of_ge hxgamma) ((D.noncontact x hx).mp hn).1)
    · simpa only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hx] using hdom (ContactArea.E F x)
  rw [lift, he, hG.left_eq x (hxgamma.trans hgamma.le)]
  ring

/-- Equality with the actual lower outer bias on the right contact set. -/
theorem lift_eq_right (hF : 1 < F) (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hbeta : z < D.beta)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hbetax : D.beta ≤ x) :
    lift F eta (PairPremiumRegularity.value F cost r j eta) i C x =
      CanonicalObstacleShape.lower F eta cost r j x - cost := by
  have he : C (ContactArea.E F x) = CanonicalObstacleShape.transformed F eta cost r i j x := by
    apply le_antisymm
    · exact le_of_not_gt (fun hn => (not_lt_of_ge hbetax) ((D.noncontact x hx).mp hn).2)
    · simpa only [CanonicalScaleShape.scaled, CIRScaleCoordinate.inverse_E hF hx] using hdom (ContactArea.E F x)
  rw [lift, he, hG.right_eq x (hbeta.le.trans hbetax)]
  ring

/-- Interior derivatives are obtained from local equality with the actual
Poisson-plus-harmonic primitive. -/
theorem lift_hasDerivAt_interior (hF : 1 < F) {x : ℝ} (hx : 0 < x)
    (hgamma : D.gamma < x) (hbeta : x < D.beta) :
    HasDerivAt (lift F eta (PairPremiumRegularity.value F cost r j eta) i C)
      (interiorSlope F eta (PairPremiumRegularity.value F cost r j eta) i D.slope x) x :=
  (affineMiddle_hasDerivAt hF hx eta _ i D.slope D.intercept).congr_of_eventuallyEq
    (lift_eventuallyEq_interior D hx hgamma hbeta)

private theorem lift_deriv_interior_closed (hF : 1 < F) (hC : Continuous C)
    {x : ℝ} (hx : 0 < x) (hmid : x ∈ Icc D.gamma D.beta)
    (hd : DifferentiableAt ℝ (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x) :
    deriv (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x =
      interiorSlope F eta (PairPremiumRegularity.value F cost r j eta) i D.slope x := by
  have ha : 0 < max D.gamma (x / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hab : max D.gamma (x / 2) < D.beta := max_lt D.gamma_lt_beta (by linarith [hmid.2])
  have hax : max D.gamma (x / 2) ≤ x := max_le hmid.1 (by linarith)
  rw [← (affineMiddle_hasDerivAt hF hx eta _ i D.slope D.intercept).deriv]
  apply eq_deriv_of_eqOn_Icc hab ⟨hax, hmid.2⟩ _ hd
    (affineMiddle_hasDerivAt hF hx eta _ i D.slope D.intercept).differentiableAt
  intro y hy
  exact lift_eq_interior_closed D hF hC ⟨ha.trans_le hy.1,
    (le_max_left _ _).trans hy.1, hy.2⟩

private theorem lift_deriv_left (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z) (hgamma : D.gamma < z)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hxgamma : x ≤ D.gamma)
    (hd : DifferentiableAt ℝ (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x) :
    deriv (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x =
      ActivePairBias.entranceSlope F eta j (PairPremiumRegularity.value F cost r j eta) x := by
  obtain ⟨ha, hap, hpb, _, hrb, _⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hu := (ActivePairBias.upperBias_hasDerivAt hF (ha.trans (hap.trans hpb)) hrb x).sub_const cost
  have heq := eq_deriv_of_eqOn_Icc (a := x / 2) (b := D.gamma) (by linarith)
    ⟨by linarith, hxgamma⟩ (fun y hy => lift_eq_left D hF hG hgamma hdom (by linarith [hy.1]) hy.2)
    hd hu.differentiableAt
  rw [heq]
  dsimp only [CanonicalObstacleShape.upper]
  rw [hu.deriv]
  exact ite_eq_left (hxgamma.trans (hgamma.le.trans hG.tie_mem.2.le))

private theorem lift_deriv_right (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z) (hbeta : z < D.beta)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (_hx : 0 < x) (hbetax : D.beta ≤ x)
    (hd : DifferentiableAt ℝ (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x) :
    deriv (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x =
      ActivePairBias.tailSlope F eta r (PairPremiumRegularity.value F cost r j eta) x := by
  obtain ⟨ha, _, _, hra, _, _⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  have hu := (ActivePairBias.lowerBias_hasDerivAt hF ha hra cost x).sub_const cost
  have hb : 0 < D.beta := D.gamma_nonneg.trans_lt D.gamma_lt_beta
  have heq := eq_deriv_of_eqOn_Icc (a := D.beta) (b := x + 1) (by linarith)
    ⟨hbetax, by linarith⟩ (fun y hy => lift_eq_right D hF hG hbeta hdom (hb.trans_le hy.1) hy.1)
    hd hu.differentiableAt
  rw [heq]
  dsimp only [CanonicalObstacleShape.lower]
  rw [hu.deriv]
  exact ActivePairBias.slope_eq_tail_of_ge hF ha hra
    (hG.tie_mem.1.le.trans (hbeta.le.trans hbetax))

/-- C1 gluing uses the actual derivative on both closed sides of each
contact endpoint; no second derivative at a contact is required. -/
theorem lift_C1 (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hz : 0 < z) (hgamma : D.gamma < z) (hbeta : z < D.beta)
    (hC : ConcaveOn ℝ univ C) (hCc : Continuous C)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y) :
    ContDiffOn ℝ 1 (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) (Ioi 0) := by
  let f := lift F eta (PairPremiumRegularity.value F cost r j eta) i C
  let L := ActivePairBias.entranceSlope F eta j (PairPremiumRegularity.value F cost r j eta)
  let M := interiorSlope F eta (PairPremiumRegularity.value F cost r j eta) i D.slope
  let R := ActivePairBias.tailSlope F eta r (PairPremiumRegularity.value F cost r j eta)
  have hd (x : ℝ) (hx : 0 < x) := lift_differentiableAt D hF hG hz hgamma hbeta hC hdom hx
  have hL (x : ℝ) (hx : 0 < x) (hg : x ≤ D.gamma) : deriv f x = L x :=
    lift_deriv_left D hF hc hr hrj hactive hG hgamma hdom hx hg (hd x hx)
  have hM (x : ℝ) (hx : 0 < x) (hm : x ∈ Icc D.gamma D.beta) : deriv f x = M x :=
    lift_deriv_interior_closed D hF hCc hx hm (hd x hx)
  have hR (x : ℝ) (hx : 0 < x) (hb : D.beta ≤ x) : deriv f x = R x :=
    lift_deriv_right D hF hc hr hrj hactive hG hbeta hdom hx hb (hd x hx)
  have hcL : ContinuousOn L (Ioi 0) := (ActivePairBias.entranceSlope_contDiff_one hF _ _ _).continuous.continuousOn
  have hcM : ContinuousOn M (Ioi 0) := fun x hx =>
    (interiorSlope_hasDerivAt hF hx eta _ i D.slope).continuousAt.continuousWithinAt
  have hcR : ContinuousOn R (Ioi 0) := (ActivePairBias.tailSlope_contDiffOn_one hF _ _ _).continuousOn
  have hMR : ContinuousOn (fun x => if x ≤ D.beta then M x else R x) (Ioi 0) := by
    apply ContinuousOn.if _ (hcM.mono inter_subset_left) (hcR.mono inter_subset_left)
    intro x hx
    have he : x = D.beta := by simpa only [show {x : ℝ | x ≤ D.beta} = Iic D.beta from rfl,
      frontier_Iic, mem_singleton_iff] using hx.2
    subst x
    exact (hM _ hx.1 ⟨D.gamma_lt_beta.le, le_rfl⟩).symm.trans (hR _ hx.1 le_rfl)
  have hLMR : ContinuousOn (fun x => if x ≤ D.gamma then L x else
      if x ≤ D.beta then M x else R x) (Ioi 0) := by
    apply ContinuousOn.if _ (hcL.mono inter_subset_left) (hMR.mono inter_subset_left)
    intro x hx
    have he : x = D.gamma := by simpa only [show {x : ℝ | x ≤ D.gamma} = Iic D.gamma from rfl,
      frontier_Iic, mem_singleton_iff] using hx.2
    subst x
    rw [ite_eq_left D.gamma_lt_beta.le]
    exact (hL _ hx.1 le_rfl).symm.trans (hM _ hx.1 ⟨le_rfl, D.gamma_lt_beta.le⟩)
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).mpr
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
  apply contDiffOn_zero.mpr
  apply hLMR.congr
  intro x hx
  change deriv f x = _
  dsimp only
  split_ifs with hg hb
  · exact hL x hx hg
  · exact hM x hx ⟨(lt_of_not_ge hg).le, hb⟩
  · exact hR x hx (lt_of_not_ge hb).le

private theorem lift_eventuallyEq_left (hF : 1 < F)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z) (hgamma : D.gamma < z)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hxgamma : x < D.gamma) :
    lift F eta (PairPremiumRegularity.value F cost r j eta) i C =ᶠ[𝓝 x]
      (fun y => CanonicalObstacleShape.upper F eta cost r j y - cost) := by
  filter_upwards [eventually_gt_nhds hx, eventually_lt_nhds hxgamma] with y hy hgy
  exact lift_eq_left D hF hG hgamma hdom hy hgy.le

private theorem lift_eventuallyEq_right (hF : 1 < F)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z) (hbeta : z < D.beta)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hbetax : D.beta < x) :
    lift F eta (PairPremiumRegularity.value F cost r j eta) i C =ᶠ[𝓝 x]
      (fun y => CanonicalObstacleShape.lower F eta cost r j y - cost) := by
  filter_upwards [eventually_gt_nhds hx, eventually_gt_nhds hbetax] with y hy hby
  exact lift_eq_right D hF hG hbeta hdom hy hby.le

/-- Only the two contact endpoints need to be excluded for genuine C2
regularity of the lifted least majorant. -/
theorem lift_C2_away (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hgamma : D.gamma < z) (hbeta : z < D.beta)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hxgamma : x ≠ D.gamma) (hxbeta : x ≠ D.beta) :
    ContDiffAt ℝ 2 (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x := by
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  rcases lt_or_gt_of_ne hxgamma with hg | hg
  · have hxb := hg.trans (hgamma.trans hG.tie_mem.2)
    exact ((AdjacentBiasGrowth.primitive_C2_away hF (ha.trans (hap.trans hpb)) hrb hxb.ne).sub
      contDiffAt_const).congr_of_eventuallyEq (lift_eventuallyEq_left D hF hG hgamma hdom hx hg)
  · rcases lt_or_gt_of_ne hxbeta with hb | hb
    · exact ((affineMiddle_contDiffOn hF eta _ i D.slope D.intercept).of_le (by norm_num)).contDiffAt
        (isOpen_Ioi.mem_nhds hx) |>.congr_of_eventuallyEq (lift_eventuallyEq_interior D hx hg hb)
    · have hax := hG.tie_mem.1.trans (hbeta.trans hb)
      exact ((contDiffAt_const.add (AdjacentBiasGrowth.primitive_C2_away hF ha hra hax.ne')).sub
        contDiffAt_const).congr_of_eventuallyEq (lift_eventuallyEq_right D hF hG hbeta hdom hx hb)

private theorem generator_congr {f g : ℝ → ℝ} {x : ℝ} (he : f =ᶠ[𝓝 x] g) :
    GeneratorIdentity.generator F f x = GeneratorIdentity.generator F g x := by
  simp only [GeneratorIdentity.generator, he.deriv_eq, he.deriv.deriv_eq]

/-- Exact generators on the three actual regions. -/
theorem lift_generator_branches (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hgamma : D.gamma < z) (hbeta : z < D.beta)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hxgamma : x ≠ D.gamma) (hxbeta : x ≠ D.beta) :
    GeneratorIdentity.generator F (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x =
      if x < D.gamma then PairPremiumRegularity.value F cost r j eta - GeneratorIdentity.reward eta j x
      else if x < D.beta then PairPremiumRegularity.value F cost r j eta - GeneratorIdentity.reward eta i x
      else PairPremiumRegularity.value F cost r j eta - GeneratorIdentity.reward eta r x := by
  obtain ⟨ha, hap, hpb, hra, hrb, _⟩ := PairPremiumRegularity.roots_spec hF hc hr hrj hactive
  rcases lt_or_gt_of_ne hxgamma with hg | hg
  · rw [ite_eq_left hg, generator_congr (lift_eventuallyEq_left D hF hG hgamma hdom hx hg)]
    change GeneratorIdentity.generator F (fun y => ActivePairBias.primitive F eta r j
      (PairPremiumRegularity.value F cost r j eta) (PairPremiumRegularity.upper F cost r j eta) y - cost) x = _
    simpa only [sub_eq_add_neg, GeneratorIntegrability.generator_add_const] using
      ActivePairBias.generator_primitive_of_lt hF (ha.trans (hap.trans hpb)) hrb hx
        (hg.trans (hgamma.trans hG.tie_mem.2))
  · rw [ite_eq_right (not_lt.mpr hg.le)]
    rcases lt_or_gt_of_ne hxbeta with hb | hb
    · rw [ite_eq_left hb, generator_congr (lift_eventuallyEq_interior D hx hg hb)]
      exact generator_affineMiddle hF hx eta _ i D.slope D.intercept
    · rw [ite_eq_right (not_lt.mpr hb.le),
        generator_congr (lift_eventuallyEq_right D hF hG hbeta hdom hx hb)]
      change GeneratorIdentity.generator F (fun y => ActivePairBias.lowerBias F eta cost r j
        (PairPremiumRegularity.value F cost r j eta) (PairPremiumRegularity.lower F cost r j eta) y - cost) x = _
      simp only [sub_eq_add_neg, GeneratorIntegrability.generator_add_const, ActivePairBias.generator_lowerBias]
      exact ActivePairBias.generator_primitive_of_gt hF ha hra
        (hG.tie_mem.1.trans (hbeta.trans hb))

theorem lift_generator_le (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hgamma : D.gamma < min z (PairArea.peak eta i j))
    (hbeta : max z (PairArea.peak eta r i) < D.beta)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    {x : ℝ} (hx : 0 < x) (hxgamma : x ≠ D.gamma) (hxbeta : x ≠ D.beta) :
    GeneratorIdentity.generator F (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x +
      GeneratorIdentity.reward eta i x ≤ PairPremiumRegularity.value F cost r j eta := by
  rw [lift_generator_branches D hF hc hr (hri.trans hij) hactive hG
    (hgamma.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt hbeta) hdom hx hxgamma hxbeta]
  split_ifs with hg hb
  · have hreward := ActivePairBias.reward_le_above_of_le_peak hij.le
      (by linarith : 0 < (i + j) / 2) ((hg.trans hgamma).le.trans (min_le_right _ _))
    linarith
  · linarith
  · have hreward := ActivePairBias.reward_le_below_of_peak_le hri.le
      (by linarith : 0 < (r + i) / 2) ((le_max_right _ _).trans (hbeta.le.trans (le_of_not_gt hb)))
    linarith

theorem lift_generator_bounded (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hgamma : D.gamma < z) (hbeta : z < D.beta)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 < x → x ≠ D.gamma → x ≠ D.beta →
      |GeneratorIdentity.generator F (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x| ≤ K * (1 + x) := by
  let g := PairPremiumRegularity.value F cost r j eta
  let K := |g| + AdjacentBiasGrowth.rewardGrowth eta r + AdjacentBiasGrowth.rewardGrowth eta i +
    AdjacentBiasGrowth.rewardGrowth eta j
  have hr0 := AdjacentBiasGrowth.rewardGrowth_nonneg eta r
  have hi0 := AdjacentBiasGrowth.rewardGrowth_nonneg eta i
  have hj0 := AdjacentBiasGrowth.rewardGrowth_nonneg eta j
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro x hx hxg hxb
  rw [lift_generator_branches D hF hc hr hrj hactive hG hgamma hbeta hdom hx hxg hxb]
  split_ifs
  · exact (AdjacentBiasGrowth.gain_sub_reward_abs_le eta j g hx.le).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by linarith))
  · exact (AdjacentBiasGrowth.gain_sub_reward_abs_le eta i g hx.le).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by linarith))
  · exact (AdjacentBiasGrowth.gain_sub_reward_abs_le eta r g hx.le).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by linarith))

/-- The complete lifted bias has a bounded derivative, including the case
where its continuation interval reaches the entrance zero. -/
theorem lift_slope_bounded (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hz : 0 < z) (hgamma : D.gamma < z) (hbeta : z < D.beta)
    (hC : ConcaveOn ℝ univ C) (hCc : Continuous C)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y)
    (hbounded : ∃ A K : ℝ, 0 ≤ K ∧ ∀ y, y ≤ A → |C y| ≤ K) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, 0 < x →
      |deriv (lift F eta (PairPremiumRegularity.value F cost r j eta) i C) x| ≤ K := by
  let g := PairPremiumRegularity.value F cost r j eta
  have hb : 0 < D.beta := D.gamma_nonneg.trans_lt D.gamma_lt_beta
  obtain ⟨KL, hKL, hL⟩ := entranceSlope_bounded hF eta g j D.gamma
  obtain ⟨KR, hKR, hR⟩ := ActivePairBias.slope_bounded hF (half_pos hb) eta r r g
  have hmiddle : ∃ KM : ℝ, 0 ≤ KM ∧ ∀ x, 0 < x → x ∈ Icc D.gamma D.beta →
      |interiorSlope F eta g i D.slope x| ≤ KM := by
    rcases D.gamma_nonneg.eq_or_lt with hg | hg
    · have hm := slope_zero_of_gamma_zero D hF hg.symm hbounded
      obtain ⟨K, hK, hbound⟩ := entranceSlope_bounded hF eta g i D.beta
      exact ⟨K, hK, fun x hx hmid => by rw [hm]; exact hbound x hx.le hmid.2⟩
    · obtain ⟨K, hK, hbound⟩ := interiorSlope_bounded (beta := D.beta) hF hg eta g i D.slope
      exact ⟨K, hK, fun x _ hmid => hbound x hmid⟩
  obtain ⟨KM, hKM, hM⟩ := hmiddle
  refine ⟨KL + KM + KR, by positivity, ?_⟩
  intro x hx
  have hd := lift_differentiableAt D hF hG hz hgamma hbeta hC hdom hx
  by_cases hg : x ≤ D.gamma
  · rw [lift_deriv_left D hF hc hr hrj hactive hG hgamma hdom hx hg hd]
    have hl := hL x hx.le hg
    simp only [interiorSlope, zero_div, add_zero] at hl
    exact hl.trans (by linarith)
  · by_cases hxb : x ≤ D.beta
    · rw [lift_deriv_interior_closed D hF hCc hx ⟨(lt_of_not_ge hg).le, hxb⟩ hd]
      exact (hM x hx ⟨(lt_of_not_ge hg).le, hxb⟩).trans (by linarith)
    · rw [lift_deriv_right D hF hc hr hrj hactive hG hbeta hdom hx (lt_of_not_ge hxb).le hd]
      have htail := hR x hx.le
      rw [ActivePairBias.slope, ite_eq_right (by linarith : ¬x ≤ D.beta / 2)] at htail
      exact htail.trans (by linarith)

private theorem match_left_algebra {x m g : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hmatch : interiorSlope F eta g i m x = ActivePairBias.entranceSlope F eta j g x) :
    m = CanonicalObstacleShape.leftSlope F eta i j x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  have ht := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
  have he : ActivePairBias.entranceSlope F eta j g x - ActivePairBias.entranceSlope F eta i g x =
      CanonicalObstacleShape.leftSlope F eta i j x / GreenPoisson.flux F x := by
    rw [ActivePairBias.entranceSlope, ActivePairBias.entranceSlope, ← ht]
    unfold CanonicalObstacleShape.leftSlope CanonicalObstacleShape.increment
      PairArea.curve PairCost.pairCurve PairCost.meanReward
    unfold GreenPoisson.cumulative GreenPoisson.flux
    change CIRRatio.flux (CIRRatio.gammaNormalization F) F x ≠ 0 at hq
    field_simp [hq]
    ring
  have heq : m / GreenPoisson.flux F x =
      CanonicalObstacleShape.leftSlope F eta i j x / GreenPoisson.flux F x := by
    dsimp only [interiorSlope] at hmatch
    linarith
  exact (div_left_inj' hq).mp heq

private theorem match_right_algebra {x m g : ℝ} (hF : 1 < F) (hx : 0 < x)
    (hmatch : interiorSlope F eta g i m x = ActivePairBias.tailSlope F eta r g x) :
    m = CanonicalObstacleShape.rightSlope F eta g r i x := by
  have hq := (GreenPoisson.flux_pos hF hx).ne'
  have ht := CIRRatio.gamma_cumulative_div_flux hF hx
  change GreenPoisson.cumulative F x / GreenPoisson.flux F x = ThetaKernel.theta F x at ht
  have he : ActivePairBias.tailSlope F eta r g x - ActivePairBias.entranceSlope F eta i g x =
      CanonicalObstacleShape.rightSlope F eta g r i x / GreenPoisson.flux F x := by
    rw [ActivePairBias.entranceSlope, ← ht]
    unfold ActivePairBias.tailSlope GreenPoisson.downwardDensity CanonicalObstacleShape.rightSlope
      PairArea.curve PairCost.pairCurve PairCost.meanReward
    unfold GreenPoisson.cumulative GreenPoisson.flux
    change CIRRatio.flux (CIRRatio.gammaNormalization F) F x ≠ 0 at hq
    field_simp [hq]
    ring
  have heq : m / GreenPoisson.flux F x =
      CanonicalObstacleShape.rightSlope F eta g r i x / GreenPoisson.flux F x := by
    dsimp only [interiorSlope] at hmatch
    linarith
  exact (div_left_inj' hq).mp heq

/-- The endpoint equations use the affine coefficient `m`; the manuscript's
harmonic parameter is `k = -m`. -/
theorem lift_endpoint_slopes (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (hz : 0 < z) (hgamma : D.gamma < z) (hbeta : z < D.beta)
    (hC : ConcaveOn ℝ univ C) (hCc : Continuous C)
    (hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤ C y) :
    (0 < D.gamma → D.slope = CanonicalObstacleShape.leftSlope F eta i j D.gamma) ∧
      D.slope = CanonicalObstacleShape.rightSlope F eta
        (PairPremiumRegularity.value F cost r j eta) r i D.beta := by
  have hd (x : ℝ) (hx : 0 < x) := lift_differentiableAt D hF hG hz hgamma hbeta hC hdom hx
  constructor
  · intro hg
    apply match_left_algebra hF hg
    exact (lift_deriv_interior_closed D hF hCc hg ⟨le_rfl, D.gamma_lt_beta.le⟩ (hd _ hg)).symm.trans
      (lift_deriv_left D hF hc hr hrj hactive hG hgamma hdom hg le_rfl (hd _ hg))
  · have hb := D.gamma_nonneg.trans_lt D.gamma_lt_beta
    apply match_right_algebra hF hb
    exact (lift_deriv_interior_closed D hF hCc hb ⟨D.gamma_lt_beta.le, le_rfl⟩ (hd _ hb)).symm.trans
      (lift_deriv_right D hF hc hr hrj hactive hG hbeta hdom hb le_rfl (hd _ hb))

end Interval

/-- A measurable extension of the literal canonical state-space lift.
Only its values on the positive CIR state space are used in verification. -/
def middle {F : ℝ} (hF : 1 < F) (eta cost r i j x : ℝ) : ℝ :=
  if 0 < x then lift F eta (PairPremiumRegularity.value F cost r j eta) i
    (CanonicalMajorantExistence.majorant hF eta cost r i j) x else 0

theorem middle_positive {F : ℝ} (hF : 1 < F) (eta cost r i j : ℝ) {x : ℝ} (hx : 0 < x) :
    middle hF eta cost r i j x = lift F eta (PairPremiumRegularity.value F cost r j eta) i
      (CanonicalMajorantExistence.majorant hF eta cost r i j) x := by
  simp only [middle, ite_eq_left hx]

theorem middle_eventuallyEq {F : ℝ} (hF : 1 < F) (eta cost r i j : ℝ) {x : ℝ} (hx : 0 < x) :
    middle hF eta cost r i j =ᶠ[𝓝 x] lift F eta (PairPremiumRegularity.value F cost r j eta) i
      (CanonicalMajorantExistence.majorant hF eta cost r i j) := by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact middle_positive hF eta cost r i j hy

/-- Pure analytic data consumed by the separate stochastic verification
module. Every field below is a conclusion of the parameter theorem. -/
structure Certificate (F eta i g : ℝ) (f : ℝ → ℝ) where
  knots : Finset ℝ
  measurable : Measurable f
  first : ContDiffOn ℝ 1 f (Ioi 0)
  second : ContDiffOn ℝ 2 f (Ioi 0 \ (knots : Set ℝ))
  slopeConstant : ℝ
  slope_nonneg : 0 ≤ slopeConstant
  slope_bound : ∀ y, 0 < y → |deriv f y| ≤ slopeConstant
  generatorConstant : ℝ
  generator_nonneg : 0 ≤ generatorConstant
  generator_bound : ∀ y, 0 < y → y ∉ knots →
    |GeneratorIdentity.generator F f y| ≤ generatorConstant * (1 + y)
  generator_le : ∀ y, 0 < y → y ∉ knots →
    GeneratorIdentity.generator F f y + GeneratorIdentity.reward eta i y ≤ g

/-- The analytic certificate can be obtained for any valid interval of the
actual envelope. Its exceptional set is exactly that same interval's endpoints. -/
theorem exists_regularity_of_interval {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0)
    {z : ℝ} (hG : CanonicalObstacleShape.Geometry F eta cost r i j z)
    (D : IntervalData F eta cost r i j (CanonicalMajorantExistence.majorant hF eta cost r i j))
    (hg : D.gamma < min z (PairArea.peak eta i j))
    (hb : max z (PairArea.peak eta r i) < D.beta) :
    ∃ R : Certificate F eta i (PairPremiumRegularity.value F cost r j eta)
      (middle hF eta cost r i j), R.knots = {D.gamma, D.beta} := by
  classical
  have hC := CanonicalMajorantExistence.majorant_concave hF hc hr hri hij hactive hD
  have hCc := CanonicalMajorantExistence.majorant_continuous hF hc hr hri hij hactive hD
  have hdom := CanonicalMajorantExistence.le_majorant hF hc hr hri hij hactive hD
  have hbound := CanonicalMajorantExistence.majorant_left_bounded hF hc hr hri hij hactive hD
  have hgz : D.gamma < z := hg.trans_le (min_le_left _ _)
  have hzb : z < D.beta := (le_max_left _ _).trans_lt hb
  have hz : 0 < z := D.gamma_nonneg.trans_lt hgz
  have hfirst := lift_C1 D hF hc hr (hri.trans hij) hactive hG hz hgz hzb hC hCc hdom
  obtain ⟨K, hK, hslope⟩ := lift_slope_bounded D hF hc hr (hri.trans hij) hactive hG
    hz hgz hzb hC hCc hdom hbound
  obtain ⟨M, hM, hgen⟩ := lift_generator_bounded D hF hc hr (hri.trans hij) hactive hG hgz hzb hdom
  refine ⟨⟨{D.gamma, D.beta}, ?_, ?_, ?_, K, hK, ?_, M, hM, ?_, ?_⟩, rfl⟩
  · exact (lift_continuousOn hF hCc).measurable_piecewise continuous_const.continuousOn measurableSet_Ioi
  · exact hfirst.congr (fun x hx => middle_positive hF eta cost r i j hx)
  · intro x hx
    have hne : x ≠ D.gamma ∧ x ≠ D.beta := by simpa only [Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff, not_or] using hx.2
    exact ((lift_C2_away D hF hc hr (hri.trans hij) hactive hG hgz hzb hdom hx.1 hne.1 hne.2).congr_of_eventuallyEq
      (middle_eventuallyEq hF eta cost r i j hx.1)).contDiffWithinAt
  · intro x hx
    rw [(middle_eventuallyEq hF eta cost r i j hx).deriv_eq]
    exact hslope x hx
  · intro x hx hn
    have hne : x ≠ D.gamma ∧ x ≠ D.beta := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hn
    rw [generator_congr (middle_eventuallyEq hF eta cost r i j hx)]
    exact hgen x hx hne.1 hne.2
  · intro x hx hn
    have hne : x ≠ D.gamma ∧ x ≠ D.beta := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hn
    rw [generator_congr (middle_eventuallyEq hF eta cost r i j hx)]
    exact lift_generator_le D hF hc hr hri hij hactive hG hg hb hdom hx hne.1 hne.2

/-- C1 and the proved uniform derivative bound give a global Lipschitz
bound on the whole positive state space. No property of the zero extension
on the nonpositive half-line is asserted. -/
theorem Certificate.lipschitz {F eta i g : ℝ} {f : ℝ → ℝ}
    (R : Certificate F eta i g f) :
    LipschitzOnWith ⟨R.slopeConstant, R.slope_nonneg⟩ f (Ioi 0) := by
  apply (convex_Ioi (0 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
  · intro x hx
    exact ((R.first.differentiableOn one_ne_zero) x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
  · intro x hx
    change |deriv f x| ≤ R.slopeConstant
    exact R.slope_bound x hx

/-- The actual least envelope has all the state-space regularity required
by verification. Inputs are only model, active-pair and deletion-gap conditions;
no desired contact geometry, regularity or generator conclusion is assumed. -/
theorem exists_regularity {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    Nonempty (Certificate F eta i (PairPremiumRegularity.value F cost r j eta)
      (middle hF eta cost r i j)) := by
  obtain ⟨z, hG, gamma, beta, m, c, hgamma0, hg, hb, hgb, hnon, haff⟩ :=
    CanonicalContactGeometry.exists_canonical_interval hF hc hr hri hij hactive hD
  let D : IntervalData F eta cost r i j (CanonicalMajorantExistence.majorant hF eta cost r i j) :=
    ⟨gamma, beta, m, c, hgamma0, hgb, hnon, haff⟩
  obtain ⟨R, _⟩ := exists_regularity_of_interval hF hc hr hri hij hactive hD hG D hg hb
  exact ⟨R⟩

end ItoPort.CanonicalMiddleRegularity
