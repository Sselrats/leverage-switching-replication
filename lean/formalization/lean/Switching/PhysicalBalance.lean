import Switching.BalancedOccupation
import Switching.ParameterResidual
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Physical and normalized compact-balanced measure classes

The physical parameters are `a = kappa * theta` and
`xiSq = 2 * kappa * theta / F`. Scaling the state by `theta` conjugates
the physical differential operator to `kappa` times the normalized one.
Occupation measures are pushed forward, while switching measures are also
multiplied by `kappa`, reflecting the change of time unit.

All test functions, measure maps, and balance equations below are actual
objects. The correspondence does not assert a stochastic realization or
an equality of long-run gains. Objective scaling is a separate task.
-/

noncomputable section
namespace Switching.PhysicalBalance

open MeasureTheory Set Filter
open scoped BigOperators

def generator (F theta kappa : ℝ) (u : ℝ → ℝ) (v : ℝ) : ℝ :=
  ParameterResidual.physicalGenerator (kappa * theta) kappa (2 * kappa * theta / F) u v

/-- Pull a physical test back to the normalized state coordinate. -/
def scaleTest (theta : ℝ) (hθ : 0 < theta) (φ : CompactBalance.TestFunction) :
    CompactBalance.TestFunction where
  toFun x := φ (theta * x)
  smooth := φ.smooth.comp (contDiff_const.mul contDiff_id)
  compact := φ.compact.comp_homeomorph (Homeomorph.mulLeft₀ theta hθ.ne')
  positive := by
    intro x hx
    have hpre := tsupport_comp_subset_preimage φ.toFun
      (continuous_const.mul continuous_id) hx
    have hp : 0 < theta * x := φ.positive hpre
    exact (mul_pos_iff_of_pos_left hθ).mp hp

/-- Pull a normalized test back to the physical state coordinate. -/
def unscaleTest (theta : ℝ) (hθ : 0 < theta) (φ : CompactBalance.TestFunction) :
    CompactBalance.TestFunction := scaleTest theta⁻¹ (inv_pos.mpr hθ) φ

@[simp] theorem scaleTest_apply (theta : ℝ) (hθ : 0 < theta)
    (φ : CompactBalance.TestFunction) (x : ℝ) : scaleTest theta hθ φ x = φ (theta * x) := rfl

@[simp] theorem unscaleTest_apply (theta : ℝ) (hθ : 0 < theta)
    (φ : CompactBalance.TestFunction) (v : ℝ) :
    unscaleTest theta hθ φ v = φ (theta⁻¹ * v) := rfl

@[simp] theorem scale_unscale_test (theta : ℝ) (hθ : 0 < theta)
    (φ : CompactBalance.TestFunction) :
    (scaleTest theta hθ (unscaleTest theta hθ φ)).toFun = φ.toFun := by
  funext x
  simp [hθ.ne']

@[simp] theorem unscale_scale_test (theta : ℝ) (hθ : 0 < theta)
    (φ : CompactBalance.TestFunction) :
    (unscaleTest theta hθ (scaleTest theta hθ φ)).toFun = φ.toFun := by
  funext v
  simp [hθ.ne']

theorem deriv_scale (theta : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (x : ℝ) :
    deriv (fun y => u (theta * y)) x = theta * deriv u (theta * x) := by
  have h := (hu (theta * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul theta)
  simpa only [Function.comp_def, mul_one, mul_comm] using h.deriv

theorem second_deriv_scale (theta : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    deriv (deriv (fun y => u (theta * y))) x = theta ^ 2 * deriv (deriv u) (theta * x) := by
  have hfirst : deriv (fun y => u (theta * y)) = fun y => theta * deriv u (theta * y) :=
    funext fun y => deriv_scale theta (hu.differentiable (by norm_num)) y
  have hdu : ContDiff ℝ 1 (deriv u) := hu.deriv'
  rw [hfirst, deriv_const_mul_field, deriv_scale theta (hdu.differentiable (by norm_num))]
  ring

/-- The state transformation and the time factor are separate: the factor
`kappa` must also appear in transformed switching measures. -/
theorem generator_conjugacy (F theta kappa : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (x : ℝ) :
    generator F theta kappa u (theta * x) =
      kappa * GeneratorIdentity.generator F (fun y => u (theta * y)) x := by
  unfold generator ParameterResidual.physicalGenerator GeneratorIdentity.generator
  rw [deriv_scale theta (hu.differentiable (by norm_num)), second_deriv_scale theta hu]
  ring

variable {Label : Type*}

def toPhysicalOccupation (theta : ℝ) (m : Label → Measure ℝ) : Label → Measure ℝ :=
  fun i => (m i).map (fun x => theta * x)

def toPhysicalSwitching (theta kappa : ℝ) (n : OccupationGap.Edge Label → Measure ℝ) :
    OccupationGap.Edge Label → Measure ℝ :=
  fun e => ENNReal.ofReal kappa • (n e).map (fun x => theta * x)

def toNormalizedOccupation (theta : ℝ) (m : Label → Measure ℝ) : Label → Measure ℝ :=
  toPhysicalOccupation theta⁻¹ m

def toNormalizedSwitching (theta kappa : ℝ) (n : OccupationGap.Edge Label → Measure ℝ) :
    OccupationGap.Edge Label → Measure ℝ := toPhysicalSwitching theta⁻¹ kappa⁻¹ n

theorem integral_toPhysicalOccupation (theta : ℝ) (hθ : 0 < theta)
    (m : Label → Measure ℝ) (i : Label) (f : ℝ → ℝ) :
    (∫ v, f v ∂toPhysicalOccupation theta m i) = ∫ x, f (theta * x) ∂m i :=
  (Homeomorph.mulLeft₀ theta hθ.ne').isClosedEmbedding.integral_map f

theorem integral_toPhysicalSwitching (theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 ≤ kappa)
    (n : OccupationGap.Edge Label → Measure ℝ) (e : OccupationGap.Edge Label) (f : ℝ → ℝ) :
    (∫ v, f v ∂toPhysicalSwitching theta kappa n e) = kappa * ∫ x, f (theta * x) ∂n e := by
  unfold toPhysicalSwitching
  rw [integral_smul_measure, ENNReal.toReal_ofReal hκ]
  have hm : (∫ v, f v ∂(n e).map (fun x => theta * x)) = ∫ x, f (theta * x) ∂n e :=
    (Homeomorph.mulLeft₀ theta hθ.ne').isClosedEmbedding.integral_map f
  rw [hm]
  rfl

theorem map_inv_mul_map_mul (theta : ℝ) (hθ : theta ≠ 0) (μ : Measure ℝ) :
    (μ.map (fun x => theta * x)).map (fun v => theta⁻¹ * v) = μ := by
  rw [Measure.map_map (g := fun v => theta⁻¹ * v) (f := fun x => theta * x)
    (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)]
  simp only [Function.comp_def, ← mul_assoc, inv_mul_cancel₀ hθ, one_mul, Measure.map_id']

theorem map_mul_map_inv_mul (theta : ℝ) (hθ : theta ≠ 0) (μ : Measure ℝ) :
    (μ.map (fun v => theta⁻¹ * v)).map (fun x => theta * x) = μ := by
  simpa only [inv_inv] using map_inv_mul_map_mul theta⁻¹ (inv_ne_zero hθ) μ

@[simp] theorem toNormalized_toPhysicalOccupation (theta : ℝ) (hθ : 0 < theta)
    (m : Label → Measure ℝ) :
    toNormalizedOccupation theta (toPhysicalOccupation theta m) = m := by
  funext i
  exact map_inv_mul_map_mul theta hθ.ne' (m i)

@[simp] theorem toPhysical_toNormalizedOccupation (theta : ℝ) (hθ : 0 < theta)
    (m : Label → Measure ℝ) :
    toPhysicalOccupation theta (toNormalizedOccupation theta m) = m := by
  funext i
  exact map_mul_map_inv_mul theta hθ.ne' (m i)

@[simp] theorem toNormalized_toPhysicalSwitching (theta kappa : ℝ)
    (hθ : 0 < theta) (hκ : 0 < kappa) (n : OccupationGap.Edge Label → Measure ℝ) :
    toNormalizedSwitching theta kappa (toPhysicalSwitching theta kappa n) = n := by
  funext e
  unfold toNormalizedSwitching toPhysicalSwitching
  rw [Measure.map_smul (f := fun x => theta⁻¹ * x) _ (measurable_const.mul measurable_id).aemeasurable,
    map_inv_mul_map_mul theta hθ.ne', smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ.le), inv_mul_cancel₀ hκ.ne',
    ENNReal.ofReal_one, one_smul]

@[simp] theorem toPhysical_toNormalizedSwitching (theta kappa : ℝ)
    (hθ : 0 < theta) (hκ : 0 < kappa) (n : OccupationGap.Edge Label → Measure ℝ) :
    toPhysicalSwitching theta kappa (toNormalizedSwitching theta kappa n) = n := by
  simpa only [toNormalizedSwitching, inv_inv] using
    toNormalized_toPhysicalSwitching theta⁻¹ kappa⁻¹ (inv_pos.mpr hθ) (inv_pos.mpr hκ) n

theorem map_state_positive (theta : ℝ) (hθ : 0 < theta) (μ : Measure ℝ)
    (hpos : ∀ᵐ x ∂μ, 0 < x) : ∀ᵐ v ∂μ.map (fun x => theta * x), 0 < v := by
  apply (ae_map_iff (measurable_const.mul measurable_id).aemeasurable measurableSet_Ioi).mpr
  exact hpos.mono fun _ hx => mul_pos hθ hx

variable [Fintype Label] [DecidableEq Label]

def labelBalance (F theta kappa : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) (i : Label) (φ : ℝ → ℝ) : ℝ :=
  (∫ v, generator F theta kappa φ v ∂m i) +
    (∑ e, if e.val.2 = i then ∫ v, φ v ∂n e else 0) -
      (∑ e, if e.val.1 = i then ∫ v, φ v ∂n e else 0)

def Satisfies (F theta kappa : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) : Prop :=
  ∀ i (φ : CompactBalance.TestFunction), labelBalance F theta kappa m n i φ = 0

/-- The actual physical compact-balance class, prior to any marginal
identification. Positivity of parameters is supplied to the transport theorems. -/
structure Feasible (F theta kappa : ℝ) (m : Label → Measure ℝ)
    (n : OccupationGap.Edge Label → Measure ℝ) : Prop where
  occupation_finite : ∀ i, IsFiniteMeasure (m i)
  switching_finite : ∀ e, IsFiniteMeasure (n e)
  mass_one : (∑ i, m i) univ = 1
  occupation_positive : ∀ i, ∀ᵐ v ∂m i, 0 < v
  switching_positive : ∀ e, ∀ᵐ v ∂n e, 0 < v
  balance : Satisfies F theta kappa m n

theorem labelBalance_toPhysical (F theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 ≤ kappa)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    (i : Label) (φ : CompactBalance.TestFunction) :
    labelBalance F theta kappa (toPhysicalOccupation theta m) (toPhysicalSwitching theta kappa n) i φ =
      kappa * CompactBalance.labelBalance F m n i (scaleTest theta hθ φ) := by
  have hif (p : Prop) [Decidable p] (x : ℝ) :
      (if p then kappa * x else 0) = kappa * (if p then x else 0) := by
    split_ifs <;> simp
  unfold labelBalance CompactBalance.labelBalance
  rw [integral_toPhysicalOccupation theta hθ]
  simp_rw [generator_conjugacy F theta kappa φ.smooth,
    integral_toPhysicalSwitching theta kappa hθ hκ, hif]
  rw [integral_const_mul]
  simp only [← Finset.mul_sum]
  dsimp only [scaleTest]
  ring

theorem satisfies_toPhysical (F theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 ≤ kappa)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hb : CompactBalance.Satisfies F m n) :
    Satisfies F theta kappa (toPhysicalOccupation theta m) (toPhysicalSwitching theta kappa n) := by
  intro i φ
  rw [labelBalance_toPhysical F theta kappa hθ hκ, hb i (scaleTest theta hθ φ), mul_zero]

omit [DecidableEq Label] in
theorem toPhysical_sum (theta : ℝ) (m : Label → Measure ℝ) :
    (∑ i, toPhysicalOccupation theta m i) = (∑ i, m i).map (fun x => theta * x) :=
  (Measure.map_finset_sum' (measurable_const.mul measurable_id).aemeasurable).symm

omit [DecidableEq Label] in
theorem toPhysical_mass (theta : ℝ) (m : Label → Measure ℝ) :
    (∑ i, toPhysicalOccupation theta m i) univ = (∑ i, m i) univ := by
  rw [toPhysical_sum, Measure.map_apply (f := fun x => theta * x)
    (measurable_const.mul measurable_id) MeasurableSet.univ,
    Set.preimage_univ]

theorem feasible_toPhysical (F theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 < kappa)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : BalancedOccupation.Feasible F m n) :
    Feasible F theta kappa (toPhysicalOccupation theta m) (toPhysicalSwitching theta kappa n) := by
  have : ∀ i, IsFiniteMeasure (m i) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  refine ⟨?_, ?_, ?_, ?_, ?_, satisfies_toPhysical F theta kappa hθ hκ.le hf.balance⟩
  · intro i
    change IsFiniteMeasure ((m i).map (fun x => theta * x))
    infer_instance
  · intro e
    apply Measure.smul_finite
    exact ENNReal.ofReal_ne_top
  · rw [toPhysical_mass, hf.mass_one]
  · intro i
    exact map_state_positive theta hθ (m i) (hf.occupation_positive i)
  · intro e
    exact Measure.ae_smul_measure (map_state_positive theta hθ (n e) (hf.switching_positive e)) _

/-- Inverse balance transport uses the actual inverse test and the strictly
positive time coefficient; no invariant-density assertion is needed. -/
theorem satisfies_toNormalized (F theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 < kappa)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hb : Satisfies F theta kappa m n) :
    CompactBalance.Satisfies F (toNormalizedOccupation theta m) (toNormalizedSwitching theta kappa n) := by
  intro i φ
  have h := labelBalance_toPhysical F theta kappa hθ hκ.le
    (toNormalizedOccupation theta m) (toNormalizedSwitching theta kappa n) i (unscaleTest theta hθ φ)
  rw [toPhysical_toNormalizedOccupation theta hθ, toPhysical_toNormalizedSwitching theta kappa hθ hκ,
    hb i (unscaleTest theta hθ φ), scale_unscale_test] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hκ.ne'

theorem feasible_toNormalized (F theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 < kappa)
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : Feasible F theta kappa m n) :
    BalancedOccupation.Feasible F (toNormalizedOccupation theta m) (toNormalizedSwitching theta kappa n) := by
  have : ∀ i, IsFiniteMeasure (m i) := hf.occupation_finite
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  refine ⟨?_, ?_, ?_, ?_, ?_, satisfies_toNormalized F theta kappa hθ hκ hf.balance⟩
  · intro i
    change IsFiniteMeasure ((m i).map (fun v => theta⁻¹ * v))
    infer_instance
  · intro e
    apply Measure.smul_finite
    exact ENNReal.ofReal_ne_top
  · exact (toPhysical_mass theta⁻¹ m).trans hf.mass_one
  · intro i
    exact map_state_positive theta⁻¹ (inv_pos.mpr hθ) (m i) (hf.occupation_positive i)
  · intro e
    exact Measure.ae_smul_measure
      (map_state_positive theta⁻¹ (inv_pos.mpr hθ) (n e) (hf.switching_positive e)) _

theorem feasible_toPhysical_iff (F theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 < kappa)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ) :
    Feasible F theta kappa (toPhysicalOccupation theta m) (toPhysicalSwitching theta kappa n) ↔
      BalancedOccupation.Feasible F m n := by
  constructor
  · intro hf
    have hn := feasible_toNormalized F theta kappa hθ hκ hf
    simpa only [toNormalized_toPhysicalOccupation theta hθ,
      toNormalized_toPhysicalSwitching theta kappa hθ hκ] using hn
  · exact feasible_toPhysical F theta kappa hθ hκ

theorem feasible_toNormalized_iff (F theta kappa : ℝ) (hθ : 0 < theta) (hκ : 0 < kappa)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ) :
    BalancedOccupation.Feasible F (toNormalizedOccupation theta m) (toNormalizedSwitching theta kappa n) ↔
      Feasible F theta kappa m n := by
  constructor
  · intro hf
    have hp := feasible_toPhysical F theta kappa hθ hκ hf
    simpa only [toPhysical_toNormalizedOccupation theta hθ,
      toPhysical_toNormalizedSwitching theta kappa hθ hκ] using hp
  · exact feasible_toNormalized F theta kappa hθ hκ

/-- In the CIR range `F > 1`, the actual physical marginal is the scaled
Gamma law, derived from compact balance and the normalized uniqueness
theorem rather than included in physical feasibility. -/
theorem Feasible.marginal {F theta kappa : ℝ}
    {m : Label → Measure ℝ} {n : OccupationGap.Edge Label → Measure ℝ}
    (hf : Feasible F theta kappa m n) (hF : 1 < F) (hθ : 0 < theta) (hκ : 0 < kappa) :
    (∑ i, m i) = (GammaMeasure.law F).map (fun x => theta * x) := by
  have hmarg := (feasible_toNormalized F theta kappa hθ hκ hf).marginal hF
  calc
    (∑ i, m i) = ∑ i, toPhysicalOccupation theta (toNormalizedOccupation theta m) i := by
      rw [toPhysical_toNormalizedOccupation theta hθ]
    _ = (∑ i, toNormalizedOccupation theta m i).map (fun x => theta * x) :=
      toPhysical_sum theta (toNormalizedOccupation theta m)
    _ = (GammaMeasure.law F).map (fun x => theta * x) := by rw [hmarg]

end Switching.PhysicalBalance
end
