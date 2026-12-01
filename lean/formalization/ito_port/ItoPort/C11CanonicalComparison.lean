import ItoPort.C11ScaleSupersolution

/-! # Canonical middle comparison for general locally C1,1 supersolutions

The actual particular solution is subtracted before applying the absolutely
continuous weighted-slope argument. The final leastness theorem assumes only
the manuscript's a.e. generator inequality and obstacle domination, not scale
concavity, a finite exceptional set, or comparison with the canonical middle.
-/

noncomputable section
namespace ItoPort.C11CanonicalComparison
open Switching MeasureTheory Set Filter
open CIRScaleSupersolution C11ScaleSupersolution
open scoped Topology ContDiff

theorem deriv_adjusted {F eta g i x : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hfirst : ContDiffOn ℝ 1 u (Ioi 0)) (hx : 0 < x) :
    deriv (adjusted F eta g i u) x =
      deriv u x - deriv (CanonicalObstacleShape.particular F eta g i) x := by
  have hu := (hfirst.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero
  have hp := ((particular_contDiffOn hF eta g i).contDiffAt
    (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
  exact (hu.hasDerivAt.sub hp.hasDerivAt).deriv

theorem generator_adjusted {F eta g i x : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hfirst : ContDiffOn ℝ 1 u (Ioi 0)) (hx : 0 < x)
    (hdu : DifferentiableAt ℝ (deriv u) x) :
    GeneratorIdentity.generator F (adjusted F eta g i u) x =
      GeneratorIdentity.generator F u x + GeneratorIdentity.reward eta i x - g := by
  let P := CanonicalObstacleShape.particular F eta g i
  have hP := particular_contDiffOn hF eta g i
  have hdp : DifferentiableAt ℝ (deriv P) x :=
    ((hP.deriv_of_isOpen isOpen_Ioi (m := 1) (by simp)).contDiffAt
      (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero
  have he : deriv (adjusted F eta g i u) =ᶠ[𝓝 x] (fun y => deriv u y - deriv P y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact deriv_adjusted hF hfirst hy
  have h2 := (hdu.hasDerivAt.sub hdp.hasDerivAt).congr_of_eventuallyEq he
  calc
    _ = GeneratorIdentity.generator F u x - GeneratorIdentity.generator F P x := by
      simp only [GeneratorIdentity.generator, he.eq_of_nhds, h2.deriv]
      ring
    _ = _ := by rw [generator_particular hF hx eta g i]; ring

theorem adjusted_derivative_absolutelyContinuous {F eta g i : ℝ} (hF : 1 < F)
    {u : ℝ → ℝ} (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv u))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (deriv (adjusted F eta g i u)) a b := by
  have hp : AbsolutelyContinuousOnInterval
      (deriv (CanonicalObstacleShape.particular F eta g i)) a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hab]
    exact ((particular_contDiffOn hF eta g i).deriv_of_isOpen isOpen_Ioi
      (m := 1) (by simp)).mono (fun _ hx => ha.trans_le hx.1)
  apply ((derivative_absolutelyContinuous hlip ha hab).sub hp).congr
  intro y hy
  have hy' : y ∈ Icc a b := by simpa only [uIcc_of_le hab] using hy
  have hypos : 0 < y := ha.trans_le hy'.1
  exact (deriv_adjusted hF hfirst hypos).symm

theorem adjusted_inScale_concave {F eta g i : ℝ} (hF : 1 < F)
    {u : ℝ → ℝ} (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv u))
    (hgen : ∀ᵐ x ∂volume, 0 < x →
      GeneratorIdentity.generator F u x + GeneratorIdentity.reward eta i x ≤ g) :
    ConcaveOn ℝ univ (inScale hF (adjusted F eta g i u)) := by
  apply inScale_concave_of_interval_ac hF
    (hfirst.sub ((particular_contDiffOn hF eta g i).of_le (by simp)))
    (fun _ _ ha hab => adjusted_derivative_absolutelyContinuous hF hfirst hlip ha hab)
  intro a b ha hab
  have hdac := derivative_absolutelyContinuous hlip ha hab
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hdac.ae_differentiableAt, hgen] with x hd hg hx
  have hxp : 0 < x := ha.trans hx.1
  change GeneratorIdentity.generator F (adjusted F eta g i u) x ≤ 0
  rw [generator_adjusted hF hfirst hxp
    (hd (by simpa only [uIcc_of_le hab] using ⟨hx.1.le, hx.2⟩))]
  exact sub_nonpos.mpr (hg hxp)

/-- Literal leastness for the manuscript's locally C1,1 middle supersolutions. -/
theorem canonical_middle_le {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta - PairPremiumRegularity.value F cost r j eta ≤ 0)
    {u : ℝ → ℝ} (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv u))
    (hgen : ∀ᵐ x ∂volume, 0 < x →
      GeneratorIdentity.generator F u x + GeneratorIdentity.reward eta i x ≤
        PairPremiumRegularity.value F cost r j eta)
    (hlower : ∀ x, 0 < x → CanonicalObstacleShape.obstacle F eta cost r j x ≤ u x)
    {x : ℝ} (hx : 0 < x) : CanonicalMiddleRegularity.middle hF eta cost r i j x ≤ u x := by
  have hconc := adjusted_inScale_concave hF hfirst hlip hgen
  have hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤
      inScale hF (adjusted F eta (PairPremiumRegularity.value F cost r j eta) i u) y := by
    intro y
    exact sub_le_sub_right (hlower _ (CIRScaleCoordinate.inverse_pos hF y)) _
  have hle := CanonicalMajorantExistence.majorant_le hF hc hr hri hij hactive hD hconc hdom
    (ContactArea.E F x)
  simp only [inScale, adjusted, CIRScaleCoordinate.inverse_E hF hx] at hle
  rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hx, CanonicalMiddleRegularity.lift]
  linarith

end ItoPort.C11CanonicalComparison
