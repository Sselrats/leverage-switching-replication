import Switching.GeneratorIdentity
import Switching.GammaMeasure

/-!
# Weak stationarity of the explicit Gamma density

For a `C²` test function whose compact support lies in the positive half-line,
the explicit Gamma law annihilates the differential operator
`A u = (1-x) u' + (x/F) u''`. The proof differentiates the flux `q u'`
and applies the fundamental theorem of calculus with zero boundary current.
Integrability of the generator is proved separately.

This is a weak stationary PDE identity for an explicit measure. It neither
constructs a CIR process nor identifies an invariant law of a stochastic process.
-/

noncomputable section

namespace Switching.GammaStationarity

open MeasureTheory Set Filter
open scoped Topology

/-- The probability current associated with a test function. -/
def current (F : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  CIRRatio.flux (CIRRatio.gammaNormalization F) F x * deriv u x

/-- The density times the generator is the actual derivative of `q u'`. -/
theorem current_hasDerivAt {F x : ℝ} {u : ℝ → ℝ} (hF : F ≠ 0) (hx : 0 < x)
    (hu : DifferentiableAt ℝ (deriv u) x) :
    HasDerivAt (current F u)
      (GammaMeasure.density F x * GeneratorIdentity.generator F u x) x := by
  have hd := (GeneratorIdentity.flux_hasDerivAt (CIRRatio.gammaNormalization F) hF hx).mul
    hu.hasDerivAt
  convert hd using 1
  · rfl
  · unfold GammaMeasure.density GeneratorIdentity.generator CIRRatio.flux
    ring

/-- Compact support is preserved by the current, without any smoothness premise. -/
theorem current_hasCompactSupport (F : ℝ) {u : ℝ → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (current F u) :=
  hu.deriv.mul_left

/-- Local smoothness of the flux on the positive state space. -/
theorem flux_contDiffAt (F : ℝ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 1 (CIRRatio.flux (CIRRatio.gammaNormalization F) F) x := by
  unfold CIRRatio.flux CIRRatio.density
  exact (contDiffAt_id.mul
    ((contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hx.ne')).mul
      (contDiffAt_const.mul contDiffAt_id).exp)).div_const F

/-- Vanishing near the nonpositive half-line removes the singularity of the flux at zero. -/
theorem current_contDiff (F : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hsupport : tsupport u ⊆ Ioi 0) : ContDiff ℝ 1 (current F u) := by
  have hdu : ContDiff ℝ 1 (deriv u) := hu.deriv'
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (flux_contDiffAt F (hsupport hx)).mul hdu.contDiffAt
  · have hzero := (notMem_tsupport_iff_eventuallyEq.mp hx).deriv
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hzero] with y hy
    change deriv u y = deriv (fun _ : ℝ => (0 : ℝ)) y at hy
    simp only [deriv_const] at hy
    simp only [current, hy, mul_zero]

theorem current_zero (F : ℝ) (u : ℝ → ℝ) : current F u 0 = 0 := by
  simp [current, CIRRatio.flux]

/-- The actual generator is continuous for a `C²` test function. -/
theorem generator_continuous (F : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (GeneratorIdentity.generator F u) := by
  have hdu : ContDiff ℝ 1 (deriv u) := hu.deriv'
  exact ((continuous_const.sub continuous_id).mul hdu.continuous).add
    ((continuous_id.div_const F).mul (hdu.continuous_deriv le_rfl))

/-- Both derivatives vanish off the original topological support. -/
theorem generator_hasCompactSupport (F : ℝ) {u : ℝ → ℝ}
    (hu : HasCompactSupport u) : HasCompactSupport (GeneratorIdentity.generator F u) :=
  (hu.deriv.mul_left).add (hu.deriv.deriv.mul_left)

/-- The weak identity below concerns a genuinely integrable generator. -/
theorem generator_integrable {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hcompact : HasCompactSupport u) :
    Integrable (GeneratorIdentity.generator F u) (GammaMeasure.law F) := by
  have := GammaMeasure.law_isProbabilityMeasure hF
  exact (generator_continuous F hu).integrable_of_hasCompactSupport
    (generator_hasCompactSupport F hcompact)

/-- The explicit Gamma law solves the weak stationary equation on compactly supported
`C²` test functions in `(0,∞)`. No process-invariance conclusion is asserted. -/
theorem integral_generator_eq_zero {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hcompact : HasCompactSupport u)
    (hsupport : tsupport u ⊆ Ioi 0) :
    (∫ x, GeneratorIdentity.generator F u x ∂GammaMeasure.law F) = 0 := by
  rw [GammaMeasure.integral_law hF]
  have heq : (∫ x in Ioi (0 : ℝ),
      GeneratorIdentity.generator F u x * GammaMeasure.density F x) =
      ∫ x in Ioi (0 : ℝ), deriv (current F u) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    rw [(current_hasDerivAt (ThetaKernel.parameter_pos hF).ne' hx
      (hu.differentiable_deriv_two x)).deriv]
    exact mul_comm _ _
  rw [heq, HasCompactSupport.integral_Ioi_deriv_eq (current_contDiff F hu hsupport)
    (current_hasCompactSupport F hcompact), current_zero, neg_zero]

/-- A finite-interval version that derives compact support from explicit vanishing.
The interval lies strictly inside the state space, including its lower endpoint. -/
theorem integral_generator_eq_zero_of_zero_off_Icc {F a b : ℝ} (hF : 1 < F)
    (ha : 0 < a) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x ∉ Icc a b → u x = 0) :
    (∫ x, GeneratorIdentity.generator F u x ∂GammaMeasure.law F) = 0 := by
  have hs : Function.support u ⊆ Icc a b := by
    intro x hx
    by_contra h
    exact hx (hzero x h)
  have ht : tsupport u ⊆ Icc a b := closure_minimal hs isClosed_Icc
  exact integral_generator_eq_zero hF hu
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs)
    (fun x hx => lt_of_lt_of_le ha (ht hx).1)

/-- Integrability and the weak stationary PDE identity in one statement. -/
theorem weak_stationary {F : ℝ} (hF : 1 < F) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hcompact : HasCompactSupport u)
    (hsupport : tsupport u ⊆ Ioi 0) :
    Integrable (GeneratorIdentity.generator F u) (GammaMeasure.law F) ∧
      (∫ x, GeneratorIdentity.generator F u x ∂GammaMeasure.law F) = 0 :=
  ⟨generator_integrable hF hu hcompact,
    integral_generator_eq_zero hF hu hcompact hsupport⟩

end Switching.GammaStationarity

end
