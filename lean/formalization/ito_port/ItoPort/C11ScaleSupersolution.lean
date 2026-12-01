import ItoPort.CIRScaleSupersolution
import ItoPort.C11Steklov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # C1,1 supersolutions are concave in CIR scale

The weighted derivative q u' is absolutely continuous on every positive
compact interval. Its a.e. derivative is the invariant density times the
CIR generator. The fundamental theorem of calculus gives monotonicity,
without restricting the exceptional set to finitely many knots.
-/

noncomputable section
namespace ItoPort.C11ScaleSupersolution
open Switching MeasureTheory Set Filter
open CIRScaleSupersolution
open scoped Topology ContDiff

theorem derivative_absolutelyContinuous {u : ℝ → ℝ}
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv u))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (deriv u) a b := by
  have hs : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hx => ha.trans_le hx.1
  obtain ⟨K, hK⟩ := (hlip.mono hs).exists_lipschitzOnWith_of_compact isCompact_Icc
  exact (show LipschitzOnWith K (deriv u) (uIcc a b) by
    simpa only [uIcc_of_le hab] using hK).absolutelyContinuousOnInterval

theorem weighted_hasDerivAt {F x : ℝ} (hF : 1 < F) (hx : 0 < x)
    {u : ℝ → ℝ} (hd : DifferentiableAt ℝ (deriv u) x) :
    HasDerivAt (fun y => deriv u y * GreenPoisson.flux F y)
      (GammaMeasure.density F x * GeneratorIdentity.generator F u x) x := by
  convert hd.hasDerivAt.mul (GreenPoisson.flux_hasDerivAt hF hx) using 1
  unfold GreenPoisson.flux CIRRatio.flux GammaMeasure.density GeneratorIdentity.generator
  ring

/-- Compact absolute continuity, rather than a finite exceptional set,
supplies the fundamental theorem needed for concavity. -/
theorem inScale_concave_of_interval_ac {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (deriv u) a b)
    (hgen : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∀ᵐ x ∂volume.restrict (Ioc a b), GeneratorIdentity.generator F u x ≤ 0) :
    ConcaveOn ℝ univ (inScale hF u) := by
  have hw : AntitoneOn (fun x => deriv u x * GreenPoisson.flux F x) (Ioi 0) := by
    intro a ha b hb hab
    have hdac := hac a b ha hab
    have hqac : AbsolutelyContinuousOnInterval (GreenPoisson.flux F) a b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      rw [uIcc_of_le hab]
      exact ((PairCurveSmooth.flux_contDiffOn F).of_le (by simp)).mono
        (fun _ hx => ha.trans_le hx.1)
    have hwac := hdac.fun_mul hqac
    apply sub_nonpos.mp
    rw [← hwac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab]
    apply integral_nonpos_of_ae
    change ∀ᵐ x ∂volume.restrict (Ioc a b),
      deriv (fun y => deriv u y * GreenPoisson.flux F y) x ≤ 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hg := (ae_restrict_iff' measurableSet_Ioc).mp (hgen a b ha hab)
    filter_upwards [hdac.ae_differentiableAt, hg] with x hd hg hx
    have hxp : 0 < x := ha.trans hx.1
    have hder := weighted_hasDerivAt hF hxp
      (hd (by simpa only [uIcc_of_le hab] using ⟨hx.1.le, hx.2⟩))
    rw [hder.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (GammaMeasure.density_nonneg hF hxp.le) (hg hx)
  have hu (x : ℝ) (hx : 0 < x) :=
    (hfirst.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt one_ne_zero
  have hm : Antitone (deriv (inScale hF u)) := by
    intro a b hab
    rw [inScale_deriv hF hu, inScale_deriv hF hu]
    exact hw (CIRScaleCoordinate.inverse_pos hF a) (CIRScaleCoordinate.inverse_pos hF b)
      ((CIRScaleCoordinate.inverse_strictMono hF).monotone hab)
  exact hm.concaveOn_univ_of_deriv (fun y =>
    (inScale_hasDerivAt hF (hu _ (CIRScaleCoordinate.inverse_pos hF y))).differentiableAt)

/-- A locally C1,1 positive-domain generator supersolution is concave in scale. -/
theorem inScale_concave {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hfirst : ContDiffOn ℝ 1 u (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv u))
    (hgen : ∀ᵐ x ∂volume, 0 < x → GeneratorIdentity.generator F u x ≤ 0) :
    ConcaveOn ℝ univ (inScale hF u) := by
  apply inScale_concave_of_interval_ac hF hfirst
    (fun _ _ ha hab => derivative_absolutelyContinuous hlip ha hab)
  intro a b ha _
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hgen] with x hx hxi
  exact hx (ha.trans hxi.1)

end ItoPort.C11ScaleSupersolution
