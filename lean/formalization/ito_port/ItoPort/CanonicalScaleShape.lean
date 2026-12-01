import ItoPort.CanonicalObstacleShape
import ItoPort.CIRScaleCoordinate
import Mathlib.Analysis.Convex.Deriv

/-!
# The actual canonical obstacle in real scale coordinates

The genuine CIR scale inverse transports the already proved obstacle
derivatives and shape. All convexity, concavity and corner conclusions are
derived from the actual canonical pair. No desired shape is a premise of
the canonical parameter wrapper.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CanonicalScaleShape
open Switching Set Filter
open scoped Topology
open CanonicalObstacleShape CIRScaleCoordinate

def scaled {F : ℝ} (hF : 1 < F) (eta cost r i j y : ℝ) : ℝ :=
  transformed F eta cost r i j (inverse hF y)

def leftEnd (F eta i j z : ℝ) : ℝ := ContactArea.E F (min z (PairArea.peak eta i j))

def rightEnd (F eta r i z : ℝ) : ℝ := ContactArea.E F (max z (PairArea.peak eta r i))

theorem scaled_continuous {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hrj : r < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    Continuous (scaled hF eta cost r i j) := by
  exact (transformed_continuousOn hF hc hr hrj hactive).comp_continuous
    (inverse_continuous hF) (inverse_pos hF)

theorem scaled_hasDerivAt_of_lt {F eta cost r i j z y : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z) (hz : 0 < z) (hy : y < ContactArea.E F z) :
    HasDerivAt (scaled hF eta cost r i j)
      (leftSlope F eta i j (inverse hF y)) y := by
  have hxy : inverse hF y < z := by
    simpa only [inverse_E hF hz] using inverse_strictMono hF hy
  have hd := (hG.left_deriv _ (inverse_pos hF y) hxy).comp y (inverse_hasDerivAt hF y)
  convert! hd using 1
  exact (div_mul_cancel₀ _ (GreenPoisson.flux_pos hF (inverse_pos hF y)).ne').symm

theorem scaled_hasDerivAt_of_gt {F eta cost r i j z y : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z) (hz : 0 < z) (hy : ContactArea.E F z < y) :
    HasDerivAt (scaled hF eta cost r i j)
      (rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i (inverse hF y)) y := by
  have hxy : z < inverse hF y := by
    simpa only [inverse_E hF hz] using inverse_strictMono hF hy
  have hd := (hG.right_deriv _ hxy).comp y (inverse_hasDerivAt hF y)
  convert! hd using 1
  exact (div_mul_cancel₀ _ (GreenPoisson.flux_pos hF (inverse_pos hF y)).ne').symm

theorem scaled_differentiableAt {F eta cost r i j z y : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z) (hz : 0 < z) (hy : y ≠ ContactArea.E F z) :
    DifferentiableAt ℝ (scaled hF eta cost r i j) y := by
  rcases lt_or_gt_of_ne hy with hy | hy
  · exact (scaled_hasDerivAt_of_lt hF hG hz hy).differentiableAt
  · exact (scaled_hasDerivAt_of_gt hF hG hz hy).differentiableAt

theorem scaled_deriv {F eta cost r i j z y : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z) (hz : 0 < z) (hy : y ≠ ContactArea.E F z) :
    deriv (scaled hF eta cost r i j) y =
      weightedSlope F eta (PairPremiumRegularity.value F cost r j eta) r i j z (inverse hF y) := by
  rcases lt_or_gt_of_ne hy with hy | hy
  · have hxy : inverse hF y ≤ z := by
      simpa only [inverse_E hF hz] using (inverse_strictMono hF hy).le
    rw [(scaled_hasDerivAt_of_lt hF hG hz hy).deriv, weightedSlope, ite_eq_left hxy]
  · have hxy : ¬inverse hF y ≤ z := by
      apply not_le.mpr
      simpa only [inverse_E hF hz] using inverse_strictMono hF hy
    rw [(scaled_hasDerivAt_of_gt hF hG hz hy).deriv, weightedSlope, ite_eq_right hxy]

theorem scaled_left_deriv_tie {F eta cost r i j z : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z) (hz : 0 < z) :
    HasDerivWithinAt (scaled hF eta cost r i j) (leftSlope F eta i j z)
      (Iic (ContactArea.E F z)) (ContactArea.E F z) := by
  have hd := hG.left_deriv_tie.comp_of_eq (ContactArea.E F z)
    (inverse_hasDerivAt hF (ContactArea.E F z)).hasDerivWithinAt
    (show MapsTo (inverse hF) (Iic (ContactArea.E F z)) (Iic z) from fun y hy => by
      change inverse hF y ≤ z
      simpa only [inverse_E hF hz] using (inverse_strictMono hF).monotone hy)
    (inverse_E hF hz).symm
  convert! hd using 1
  rw [inverse_E hF hz, div_mul_cancel₀ _ (GreenPoisson.flux_pos hF hz).ne']

theorem scaled_right_deriv_tie {F eta cost r i j z : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z) (hz : 0 < z) :
    HasDerivWithinAt (scaled hF eta cost r i j)
      (rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i z)
      (Ici (ContactArea.E F z)) (ContactArea.E F z) := by
  have hd := hG.right_deriv_tie.comp_of_eq (ContactArea.E F z)
    (inverse_hasDerivAt hF (ContactArea.E F z)).hasDerivWithinAt
    (show MapsTo (inverse hF) (Ici (ContactArea.E F z)) (Ici z) from fun y hy => by
      change z ≤ inverse hF y
      simpa only [inverse_E hF hz] using (inverse_strictMono hF).monotone hy)
    (inverse_E hF hz).symm
  convert! hd using 1
  rw [inverse_E hF hz, div_mul_cancel₀ _ (GreenPoisson.flux_pos hF hz).ne']

theorem endpoints_order {F eta g r i j z : ℝ} (hF : 1 < F)
    (hS : Shape F eta g r i j z) :
    leftEnd F eta i j z ≤ ContactArea.E F z ∧
      ContactArea.E F z ≤ rightEnd F eta r i z ∧
      leftEnd F eta i j z < rightEnd F eta r i z := by
  have hz := hS.left_end_pos.trans_le (min_le_left _ _)
  have hR := hS.left_end_pos.trans hS.middle_nontrivial
  exact ⟨(E_strictMonoOn hF).monotoneOn hS.left_end_pos hz (min_le_left _ _),
    (E_strictMonoOn hF).monotoneOn hz hR (le_max_left _ _),
    E_strictMonoOn hF hS.left_end_pos hR hS.middle_nontrivial⟩

theorem scaled_left_strictConcave {F eta cost r i j z : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z)
    (hS : Shape F eta (PairPremiumRegularity.value F cost r j eta) r i j z)
    (hcont : Continuous (scaled hF eta cost r i j)) :
    StrictConcaveOn ℝ (Iic (leftEnd F eta i j z)) (scaled hF eta cost r i j) := by
  have hz := hS.left_end_pos.trans_le (min_le_left _ _)
  have hLt := (endpoints_order hF hS).1
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Iic _) hcont.continuousOn
  rw [interior_Iic]
  intro x hx y hy hxy
  change x < leftEnd F eta i j z at hx
  change y < leftEnd F eta i j z at hy
  rw [scaled_deriv hF hG hz (hx.trans_le hLt).ne,
    scaled_deriv hF hG hz (hy.trans_le hLt).ne]
  have hxL : inverse hF x < min z (PairArea.peak eta i j) := by
    simpa only [leftEnd, inverse_E hF hS.left_end_pos] using inverse_strictMono hF hx
  have hyL : inverse hF y < min z (PairArea.peak eta i j) := by
    simpa only [leftEnd, inverse_E hF hS.left_end_pos] using inverse_strictMono hF hy
  exact hS.left_tail ⟨inverse_pos hF x, hxL⟩ ⟨inverse_pos hF y, hyL⟩
    (inverse_strictMono hF hxy)

theorem scaled_right_strictConcave {F eta cost r i j z : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z)
    (hS : Shape F eta (PairPremiumRegularity.value F cost r j eta) r i j z)
    (hcont : Continuous (scaled hF eta cost r i j)) :
    StrictConcaveOn ℝ (Ici (rightEnd F eta r i z)) (scaled hF eta cost r i j) := by
  have hz := hS.left_end_pos.trans_le (min_le_left _ _)
  have hR := hS.left_end_pos.trans hS.middle_nontrivial
  have htR := (endpoints_order hF hS).2.1
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _) hcont.continuousOn
  rw [interior_Ici]
  intro x hx y hy hxy
  change rightEnd F eta r i z < x at hx
  change rightEnd F eta r i z < y at hy
  rw [scaled_deriv hF hG hz (htR.trans_lt hx).ne',
    scaled_deriv hF hG hz (htR.trans_lt hy).ne']
  have hxR : max z (PairArea.peak eta r i) < inverse hF x := by
    simpa only [rightEnd, inverse_E hF hR] using inverse_strictMono hF hx
  have hyR : max z (PairArea.peak eta r i) < inverse hF y := by
    simpa only [rightEnd, inverse_E hF hR] using inverse_strictMono hF hy
  exact hS.right_tail hxR hyR (inverse_strictMono hF hxy)

theorem scaled_left_strictConvex {F eta cost r i j z : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z)
    (hS : Shape F eta (PairPremiumRegularity.value F cost r j eta) r i j z)
    (hcont : Continuous (scaled hF eta cost r i j)) :
    StrictConvexOn ℝ (Icc (leftEnd F eta i j z) (ContactArea.E F z))
      (scaled hF eta cost r i j) := by
  have hz := hS.left_end_pos.trans_le (min_le_left _ _)
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) hcont.continuousOn
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [scaled_deriv hF hG hz hx.2.ne, scaled_deriv hF hG hz hy.2.ne]
  have hm (w : ℝ) (hw : w ∈ Ioo (leftEnd F eta i j z) (ContactArea.E F z)) :
      inverse hF w ∈ Icc (min z (PairArea.peak eta i j)) (max z (PairArea.peak eta r i)) := by
    have hl : min z (PairArea.peak eta i j) < inverse hF w := by
      simpa only [leftEnd, inverse_E hF hS.left_end_pos] using inverse_strictMono hF hw.1
    have hr : inverse hF w < z := by
      simpa only [inverse_E hF hz] using inverse_strictMono hF hw.2
    exact ⟨hl.le, hr.le.trans (le_max_left _ _)⟩
  exact hS.middle (hm x hx) (hm y hy) (inverse_strictMono hF hxy)

theorem scaled_right_strictConvex {F eta cost r i j z : ℝ} (hF : 1 < F)
    (hG : Geometry F eta cost r i j z)
    (hS : Shape F eta (PairPremiumRegularity.value F cost r j eta) r i j z)
    (hcont : Continuous (scaled hF eta cost r i j)) :
    StrictConvexOn ℝ (Icc (ContactArea.E F z) (rightEnd F eta r i z))
      (scaled hF eta cost r i j) := by
  have hz := hS.left_end_pos.trans_le (min_le_left _ _)
  have hR := hS.left_end_pos.trans hS.middle_nontrivial
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) hcont.continuousOn
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [scaled_deriv hF hG hz hx.1.ne', scaled_deriv hF hG hz hy.1.ne']
  have hm (w : ℝ) (hw : w ∈ Ioo (ContactArea.E F z) (rightEnd F eta r i z)) :
      inverse hF w ∈ Icc (min z (PairArea.peak eta i j)) (max z (PairArea.peak eta r i)) := by
    have hl : z < inverse hF w := by
      simpa only [inverse_E hF hz] using inverse_strictMono hF hw.1
    have hr : inverse hF w < max z (PairArea.peak eta r i) := by
      simpa only [rightEnd, inverse_E hF hR] using inverse_strictMono hF hw.2
    exact ⟨(min_le_left _ _).trans hl.le, hr.le⟩
  exact hS.middle (hm x hx) (hm y hy) (inverse_strictMono hF hxy)

/-- Real-scale data used by the least-concave-majorant geometry argument.
Singleton middle pieces are included, as required when the tie lies outside
the interval between the two reward crossings. -/
structure ScaleShape (v : ℝ → ℝ) (L t R : ℝ) : Prop where
  continuous : Continuous v
  left_le_tie : L ≤ t
  tie_le_right : t ≤ R
  left_lt_right : L < R
  differentiable : ∀ y, y ≠ t → DifferentiableAt ℝ v y
  left_concave : ConcaveOn ℝ (Iic L) v
  right_concave : ConcaveOn ℝ (Ici R) v
  left_convex : StrictConvexOn ℝ (Icc L t) v
  right_convex : StrictConvexOn ℝ (Icc t R) v
  corner : ∃ dl dr : ℝ, dl < dr ∧ HasDerivWithinAt v dl (Iic t) t ∧
    HasDerivWithinAt v dr (Ici t) t

theorem geometry_scaleShape {F eta cost r i j z : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hG : Geometry F eta cost r i j z) :
    ScaleShape (scaled hF eta cost r i j) (leftEnd F eta i j z)
      (ContactArea.E F z) (rightEnd F eta r i z) := by
  have hS := hG.shape hF hc hr hri hij hactive
  have hz := hS.left_end_pos.trans_le (min_le_left _ _)
  have hcont := scaled_continuous (i := i) hF hc hr (hri.trans hij) hactive
  obtain ⟨hLt, htR, hLR⟩ := endpoints_order hF hS
  exact ⟨hcont, hLt, htR, hLR, fun y hy => scaled_differentiableAt hF hG hz hy,
    (scaled_left_strictConcave hF hG hS hcont).concaveOn,
    (scaled_right_strictConcave hF hG hS hcont).concaveOn,
    scaled_left_strictConvex hF hG hS hcont, scaled_right_strictConvex hF hG hS hcont,
    ⟨_, _, hG.jump_pos, scaled_left_deriv_tie hF hG hz, scaled_right_deriv_tie hF hG hz⟩⟩

/-- The canonical parameter result contains no analytic shape premise. -/
theorem canonical_scale_shape {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta -
      PairPremiumRegularity.value F cost r j eta ≤ 0) :
    PairCost.meanReward eta i < PairPremiumRegularity.value F cost r j eta ∧
      ∃ z, Geometry F eta cost r i j z ∧
        ScaleShape (scaled hF eta cost r i j) (leftEnd F eta i j z)
          (ContactArea.E F z) (rightEnd F eta r i z) := by
  obtain ⟨hgap, z, hG, _⟩ := canonical_shape hF hc hr hri hij hactive hD
  exact ⟨hgap, z, hG, geometry_scaleShape hF hc hr hri hij hactive hG⟩

/-- Moving strictly beyond the right shape endpoint gives a concave tail
where the actual derivative exists even at the new endpoint. -/
theorem exists_right_tail {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta) :
    ∃ R : ℝ, ConcaveOn ℝ (Ici R) (scaled hF eta cost r i j) ∧
      (∀ y ∈ Ici R, DifferentiableAt ℝ (scaled hF eta cost r i j) y) ∧
      (∀ y ∈ Ici R, HasDerivAt (scaled hF eta cost r i j)
        (rightSlope F eta (PairPremiumRegularity.value F cost r j eta) r i (inverse hF y)) y) := by
  obtain ⟨z, hG⟩ := exists_geometry (i := i) hF hc hr (hri.trans hij) hactive
  have hS := geometry_scaleShape hF hc hr hri hij hactive hG
  have hz := ((hG.shape hF hc hr hri hij hactive).left_end_pos).trans_le (min_le_left _ _)
  let R := rightEnd F eta r i z + 1
  have htR : ContactArea.E F z < R := by dsimp [R]; linarith [hS.tie_le_right]
  have hd (y : ℝ) (hy : y ∈ Ici R) := scaled_hasDerivAt_of_gt hF hG hz (htR.trans_le hy)
  refine ⟨R, hS.right_concave.subset ?_ (convex_Ici _),
    fun y hy => (hd y hy).differentiableAt, hd⟩
  intro y hy
  change R ≤ y at hy
  change rightEnd F eta r i z ≤ y
  dsimp [R] at hy
  linarith

end ItoPort.CanonicalScaleShape
