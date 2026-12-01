import ItoPort.FiniteDerivativeMonotonicity
import ItoPort.CanonicalLeastMiddle

/-!
# CIR generator inequalities and concavity in scale

The scale second derivative is computed from the actual CIR flux and density.
Continuous first derivatives permit a finite exceptional set of second
derivatives. This is an analytic comparison theorem for positive-domain C1,
finite-piecewise-C2 functions; no general weak-supersolution or C1,1 stochastic
verification theorem is asserted.
-/

noncomputable section
namespace ItoPort.CIRScaleSupersolution
open Switching Set Filter
open scoped Topology ContDiff

def inScale {F : ℝ} (hF : 1 < F) (u : ℝ → ℝ) (y : ℝ) : ℝ :=
  u (CIRScaleCoordinate.inverse hF y)

theorem inScale_hasDerivAt {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ} {y : ℝ}
    (hu : DifferentiableAt ℝ u (CIRScaleCoordinate.inverse hF y)) :
    HasDerivAt (inScale hF u)
      (deriv u (CIRScaleCoordinate.inverse hF y) *
        GreenPoisson.flux F (CIRScaleCoordinate.inverse hF y)) y :=
  hu.hasDerivAt.comp y (CIRScaleCoordinate.inverse_hasDerivAt hF y)

theorem inScale_deriv {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hu : ∀ x, 0 < x → DifferentiableAt ℝ u x) (y : ℝ) :
    deriv (inScale hF u) y = deriv u (CIRScaleCoordinate.inverse hF y) *
      GreenPoisson.flux F (CIRScaleCoordinate.inverse hF y) :=
  (inScale_hasDerivAt hF (hu _ (CIRScaleCoordinate.inverse_pos hF y))).deriv

/-- The exact generator-to-scale identity at every twice differentiable
positive state, with the actual Gamma-normalized flux and density. -/
theorem inScale_deriv_hasDerivAt {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hu : ∀ x, 0 < x → DifferentiableAt ℝ u x) {y : ℝ}
    (hsecond : DifferentiableAt ℝ (deriv u) (CIRScaleCoordinate.inverse hF y)) :
    HasDerivAt (deriv (inScale hF u))
      (GreenPoisson.flux F (CIRScaleCoordinate.inverse hF y) *
        GammaMeasure.density F (CIRScaleCoordinate.inverse hF y) *
        GeneratorIdentity.generator F u (CIRScaleCoordinate.inverse hF y)) y := by
  have he : deriv (inScale hF u) = fun z => deriv u (CIRScaleCoordinate.inverse hF z) *
      GreenPoisson.flux F (CIRScaleCoordinate.inverse hF z) := funext (inScale_deriv hF hu)
  rw [he]
  have hi := CIRScaleCoordinate.inverse_hasDerivAt hF y
  have hq := GreenPoisson.flux_hasDerivAt hF (CIRScaleCoordinate.inverse_pos hF y)
  convert (hsecond.hasDerivAt.comp y hi).mul (hq.comp y hi) using 1
  · rfl
  · unfold GeneratorIdentity.generator
    simp only [Function.comp_apply]
    have heq : GreenPoisson.flux F (CIRScaleCoordinate.inverse hF y) =
        CIRScaleCoordinate.inverse hF y * GammaMeasure.density F (CIRScaleCoordinate.inverse hF y) / F := rfl
    rw [heq]
    ring

theorem inScale_deriv_continuous {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Ioi 0)) : Continuous (deriv (inScale hF u)) := by
  have hd (x : ℝ) (hx : 0 < x) := (hu.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero
  have he : deriv (inScale hF u) = fun z => deriv u (CIRScaleCoordinate.inverse hF z) *
      GreenPoisson.flux F (CIRScaleCoordinate.inverse hF z) := funext (inScale_deriv hF hd)
  rw [he, continuous_iff_continuousAt]
  intro y
  have hx := CIRScaleCoordinate.inverse_pos hF y
  exact (((hu.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
    (isOpen_Ioi.mem_nhds hx)).comp (CIRScaleCoordinate.inverse_continuous hF).continuousAt).mul
      ((GreenPoisson.flux_hasDerivAt hF hx).continuousAt.comp
        (CIRScaleCoordinate.inverse_continuous hF).continuousAt)

/-- A positive-domain C1 function with nonpositive CIR generator away from
finitely many C2 knots becomes a concave function on the whole scale line. -/
theorem inScale_concave {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ} (K : Finset ℝ)
    (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hsecond : ContDiffOn ℝ 2 u (Ioi 0 \ (K : Set ℝ)))
    (hgen : ∀ x, 0 < x → x ∉ K → GeneratorIdentity.generator F u x ≤ 0) :
    ConcaveOn ℝ univ (inScale hF u) := by
  classical
  have hd (x : ℝ) (hx : 0 < x) :=
    (hfirst.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero
  apply FiniteDerivativeMonotonicity.concave_of_deriv2_nonpos (K.image (ContactArea.E F))
    (fun y => (inScale_hasDerivAt hF (hd _ (CIRScaleCoordinate.inverse_pos hF y))).differentiableAt)
    (inScale_deriv_continuous hF hfirst)
  intro y hy
  have hx := CIRScaleCoordinate.inverse_pos hF y
  have hk : CIRScaleCoordinate.inverse hF y ∉ K := by
    intro h
    exact hy (Finset.mem_image.mpr ⟨_, h, CIRScaleCoordinate.E_inverse hF y⟩)
  have h2 : DifferentiableAt ℝ (deriv u) (CIRScaleCoordinate.inverse hF y) :=
    (((hsecond.contDiffAt ((isOpen_Ioi.sdiff K.finite_toSet.isClosed).mem_nhds
      ⟨hx, hk⟩)).derivWithin (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hs := inScale_deriv_hasDerivAt hF hd h2
  refine ⟨hs.differentiableAt, ?_⟩
  rw [hs.deriv]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (GreenPoisson.flux_pos hF hx).le (GammaMeasure.density_nonneg hF hx.le))
    (hgen _ hx hk)

def adjusted (F eta g i : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x - CanonicalObstacleShape.particular F eta g i x

theorem particular_contDiffOn {F : ℝ} (hF : 1 < F) (eta g i : ℝ) :
    ContDiffOn ℝ ∞ (CanonicalObstacleShape.particular F eta g i) (Ioi 0) := by
  have he : CanonicalMiddleRegularity.affineMiddle F eta g i 0 0 =
      CanonicalObstacleShape.particular F eta g i := by
    funext x
    simp only [CanonicalMiddleRegularity.affineMiddle, zero_mul, add_zero]
  rw [← he]
  exact CanonicalMiddleRegularity.affineMiddle_contDiffOn hF eta g i 0 0

theorem generator_particular {F x : ℝ} (hF : 1 < F) (hx : 0 < x) (eta g i : ℝ) :
    GeneratorIdentity.generator F (CanonicalObstacleShape.particular F eta g i) x =
      g - GeneratorIdentity.reward eta i x := by
  have he : CanonicalMiddleRegularity.affineMiddle F eta g i 0 0 =
      CanonicalObstacleShape.particular F eta g i := by
    funext y
    simp only [CanonicalMiddleRegularity.affineMiddle, zero_mul, add_zero]
  rw [← he]
  exact CanonicalMiddleRegularity.generator_affineMiddle hF hx eta g i 0 0

/-- Subtracting the actual particular solution converts the middle
supersolution inequality into a nonpositive CIR generator. -/
theorem generator_adjusted {F eta g i x : ℝ} (hF : 1 < F) {u : ℝ → ℝ} (K : Finset ℝ)
    (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hsecond : ContDiffOn ℝ 2 u (Ioi 0 \ (K : Set ℝ))) (hx : 0 < x) (hk : x ∉ K) :
    GeneratorIdentity.generator F (adjusted F eta g i u) x =
      GeneratorIdentity.generator F u x + GeneratorIdentity.reward eta i x - g := by
  let P := CanonicalObstacleShape.particular F eta g i
  have hP := particular_contDiffOn hF eta g i
  have hu (y : ℝ) (hy : 0 < y) :=
    (hfirst.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt one_ne_zero
  have hp (y : ℝ) (hy : 0 < y) :=
    (hP.contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by simp)
  have hdu : DifferentiableAt ℝ (deriv u) x :=
    (((hsecond.contDiffAt ((isOpen_Ioi.sdiff K.finite_toSet.isClosed).mem_nhds
      ⟨hx, hk⟩)).derivWithin (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hdp : DifferentiableAt ℝ (deriv P) x :=
    (((hP.contDiffAt (isOpen_Ioi.mem_nhds hx)).derivWithin (m := 1) (by simp))).differentiableAt one_ne_zero
  have he : deriv (adjusted F eta g i u) =ᶠ[𝓝 x] (fun y => deriv u y - deriv P y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact ((hu y hy).hasDerivAt.sub (hp y hy).hasDerivAt).deriv
  have h2 := (hdu.hasDerivAt.sub hdp.hasDerivAt).congr_of_eventuallyEq he
  calc
    _ = GeneratorIdentity.generator F u x - GeneratorIdentity.generator F P x := by
      simp only [GeneratorIdentity.generator, he.eq_of_nhds, h2.deriv]
      ring
    _ = _ := by rw [generator_particular hF hx eta g i]; ring

/-- Explicit finite-piecewise-C2 supersolutions give concave majorants in
the actual CIR scale. The finite knots are handled by continuity of the
first derivative, not by ignoring their effect on the concavity conclusion. -/
theorem adjusted_inScale_concave {F eta g i : ℝ} (hF : 1 < F)
    {u : ℝ → ℝ} (K : Finset ℝ) (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hsecond : ContDiffOn ℝ 2 u (Ioi 0 \ (K : Set ℝ)))
    (hgen : ∀ x, 0 < x → x ∉ K →
      GeneratorIdentity.generator F u x + GeneratorIdentity.reward eta i x ≤ g) :
    ConcaveOn ℝ univ (inScale hF (adjusted F eta g i u)) := by
  have hP := particular_contDiffOn hF eta g i
  apply inScale_concave hF K
    (hfirst.sub (hP.of_le (by simp)))
    (hsecond.sub ((hP.of_le (by simp)).mono sdiff_subset))
  intro x hx hk
  change GeneratorIdentity.generator F (adjusted F eta g i u) x ≤ 0
  rw [generator_adjusted (eta := eta) (g := g) (i := i) hF K hfirst hsecond hx hk]
  exact sub_nonpos.mpr (hgen x hx hk)

/-- The constructed canonical middle is below every positive-domain C1,
finite-piecewise-C2 middle supersolution dominating the lower obstacle.
Neither scale concavity nor comparison with the canonical candidate is an input. -/
theorem canonical_middle_le {F eta cost r i j : ℝ}
    (hF : 1 < F) (hc : 0 < cost) (hr : 0 ≤ r) (hri : r < i) (hij : i < j)
    (hactive : PairPremiumRegularity.Active F cost r j eta)
    (hD : PairPremiumRegularity.value F cost r i eta - PairPremiumRegularity.value F cost r j eta ≤ 0)
    {u : ℝ → ℝ} (K : Finset ℝ) (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hsecond : ContDiffOn ℝ 2 u (Ioi 0 \ (K : Set ℝ)))
    (hgen : ∀ x, 0 < x → x ∉ K →
      GeneratorIdentity.generator F u x + GeneratorIdentity.reward eta i x ≤
        PairPremiumRegularity.value F cost r j eta)
    (hlower : ∀ x, 0 < x → CanonicalObstacleShape.obstacle F eta cost r j x ≤ u x)
    {x : ℝ} (hx : 0 < x) : CanonicalMiddleRegularity.middle hF eta cost r i j x ≤ u x := by
  have hconc := adjusted_inScale_concave hF K hfirst hsecond hgen
  have hdom : ∀ y, CanonicalScaleShape.scaled hF eta cost r i j y ≤
      inScale hF (adjusted F eta (PairPremiumRegularity.value F cost r j eta) i u) y := by
    intro y
    exact sub_le_sub_right (hlower _ (CIRScaleCoordinate.inverse_pos hF y)) _
  have hle := CanonicalMajorantExistence.majorant_le hF hc hr hri hij hactive hD hconc hdom
    (ContactArea.E F x)
  simp only [inScale, adjusted, CIRScaleCoordinate.inverse_E hF hx] at hle
  rw [CanonicalMiddleRegularity.middle_positive hF eta cost r i j hx, CanonicalMiddleRegularity.lift]
  linarith

end ItoPort.CIRScaleSupersolution
