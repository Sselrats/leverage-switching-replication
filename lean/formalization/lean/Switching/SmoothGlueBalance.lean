import Switching.SmoothGlueBounds
import Switching.CompactBalanceLimit
import Switching.BalancedOccupation

/-!
# Compact-test balance for the actual matched-slope primitive

The test functions are the explicit smooth primitives from `SmoothGlue`,
multiplied by one fixed compact cutoff. Their uniform bounds are proved in
`SmoothGlueBounds`; their generators converge away from the single joining
point. Absolute continuity of the occupation measure removes that point,
while switching integrals use everywhere convergence and finite mass.

The Gamma-marginal and original-feasible-class wrappers derive this absolute
continuity. No approximation or convergence premise is supplied by the caller.
Removing the fixed cutoff, arbitrary C1,1 extension, and stochastic realization
are separate steps.
-/

noncomputable section
namespace Switching.SmoothGlueBalance
open MeasureTheory Set Filter SmoothGlue
open scoped BigOperators Topology

def primitiveTest {A B : ℝ → ℝ} {r : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (M N : ℕ) : CompactBalance.TestFunction :=
  CompactBalanceLimit.cutoffTest N (approxPrimitive M A B r)
    (approxPrimitive_contDiff_two M hA hB hr).contDiffOn

theorem primitive_differentiable {A B : ℝ → ℝ} {r : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) : Differentiable ℝ (primitive A B r) :=
  fun x => (primitive_hasDerivAt hA.continuous hB.continuousOn hr hab x).differentiableAt

/-- Local equality with an actual C1 approximating slope proves twice
differentiability of the primitive off its joining point. -/
theorem primitive_deriv_differentiableAt {A B : ℝ → ℝ} {r x : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (hne : x ≠ r) :
    DifferentiableAt ℝ (deriv (primitive A B r)) x := by
  rw [primitive_deriv hA.continuous hB.continuousOn hr hab]
  obtain ⟨M, hM⟩ := (eventually_locally_eq A B hne).exists
  exact ((approxSlope_contDiff M hA hB hr).differentiable (by norm_num) x).congr_of_eventuallyEq hM.symm

theorem deriv_tendsto {A B : ℝ → ℝ} {r : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (x : ℝ) :
    Tendsto (fun M => deriv (approxPrimitive M A B r) x) atTop
      (𝓝 (deriv (primitive A B r) x)) := by
  simp only [approxPrimitive_deriv _ hA hB hr,
    primitive_deriv hA.continuous hB.continuousOn hr hab]
  exact approxSlope_tendsto A B r x

theorem second_deriv_tendsto {A B : ℝ → ℝ} {r x : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (hne : x ≠ r) :
    Tendsto (fun M => deriv (deriv (approxPrimitive M A B r)) x) atTop
      (𝓝 (deriv (deriv (primitive A B r)) x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_second_deriv_eq hA hB hr hab hne] with M hM
  exact hM.symm

theorem cutoff_generator_tendsto {A B : ℝ → ℝ} {r x : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (hne : x ≠ r) (F : ℝ) (N : ℕ) :
    Tendsto (fun M => GeneratorIdentity.generator F (primitiveTest hA hB hr M N) x) atTop
      (𝓝 (GeneratorIdentity.generator F
        (fun y => SmoothCutoff.cutoff N y * primitive A B r y) x)) := by
  apply CompactBalanceLimit.cutoff_generator_tendsto F N
    (fun M => (approxPrimitive_contDiff_two M hA hB hr).differentiable (by norm_num))
    (primitive_differentiable hA hB hr hab)
    _ (primitive_deriv_differentiableAt hA hB hr hab hne)
    (approxPrimitive_tendsto hA hB hr hab x) (deriv_tendsto hA hB hr hab x)
    (second_deriv_tendsto hA hB hr hab hne)
  intro M
  rw [approxPrimitive_deriv M hA hB hr]
  exact (approxSlope_contDiff M hA hB hr).differentiable (by norm_num) x

theorem cutoff_generator_tendsto_ae {A B : ℝ → ℝ} {r : ℝ} {μ : Measure ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (hμ : μ ≪ volume.restrict (Ioi 0)) (F : ℝ) (N : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun M => GeneratorIdentity.generator F (primitiveTest hA hB hr M N) x)
      atTop (𝓝 (GeneratorIdentity.generator F
        (fun y => SmoothCutoff.cutoff N y * primitive A B r y) x)) := by
  apply hμ.ae_le
  filter_upwards [(volume.restrict (Ioi (0 : ℝ))).ae_ne r] with x hx
  exact cutoff_generator_tendsto hA hB hr hab hx F N

/-- Finite switching measures suffice for this fixed-cutoff limit; no
integrability of the uncut primitive against switching measures is used. -/
theorem cutoff_primitive_balance {Label : Type*} [Fintype Label] [DecidableEq Label]
    {A B : ℝ → ℝ} {r : ℝ}
    (F : ℝ) (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (hbalance : CompactBalance.Satisfies F m n) (i : Label)
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (hμ : m i ≪ volume.restrict (Ioi 0)) (N : ℕ) :
    CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff N x * primitive A B r x) = 0 := by
  obtain ⟨K, hK, hbound⟩ := SmoothGlueBounds.exists_c2_bound hA hB hr hab
    (div_pos zero_lt_one (SmoothCutoff.scale_pos N)) (2 * SmoothCutoff.scale N)
  obtain ⟨C, _, hC⟩ := CompactBalanceLimit.cutoff_generator_uniform_bound F N
    (fun M => (approxPrimitive_contDiff_two M hA hB hr).differentiable (by norm_num))
    (fun M => (approxPrimitive_contDiff_two M hA hB hr).contDiffOn) hbound
  apply CompactBalanceLimit.labelBalance_of_test_limits F m n hbalance i
    (fun M => primitiveTest hA hB hr M N) _ K C
  · exact CompactBalanceLimit.cutoff_value_uniform_bound N hK
      (fun M x hx => (hbound M x hx).1)
  · intro x
    exact (approxPrimitive_tendsto hA hB hr hab x).const_mul _
  · intro M
    exact Eventually.of_forall (hC M)
  · exact cutoff_generator_tendsto_ae hA hB hr hab hμ F N

/-- The actual Gamma marginal supplies occupation finiteness and makes
the joining point null, without an extra atomlessness assumption. -/
theorem cutoff_primitive_balance_of_gammaMarginal
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {A B : ℝ → ℝ} {r F : ℝ} (hF : 1 < F)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ e, IsFiniteMeasure (n e)] (hmarginal : ∑ i, m i = GammaMeasure.law F)
    (hbalance : CompactBalance.Satisfies F m n) (i : Label)
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (N : ℕ) :
    CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff N x * primitive A B r x) = 0 := by
  have : ∀ i, IsFiniteMeasure (m i) := GammaOccupation.occupation_isFiniteMeasure hF m hmarginal
  exact cutoff_primitive_balance F m n hbalance i hA hB hr hab
    (MenuOccupationCertificate.occupation_absolutelyContinuous m hmarginal i) N

/-- Original normalized C2 balance is enough for the explicit matched-slope
primitive: the Gamma marginal is derived from original feasibility. -/
theorem cutoff_primitive_balance_of_feasible
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {A B : ℝ → ℝ} {r F : ℝ} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hF : 1 < F)
    (hf : BalancedOccupation.Feasible F m n) (i : Label)
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (N : ℕ) :
    CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff N x * primitive A B r x) = 0 := by
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  exact cutoff_primitive_balance_of_gammaMarginal hF m n (hf.marginal hF) hf.balance i
    hA hB hr hab N

/-- A constant is added before the cutoff, retaining its contribution to
each label's incoming and outgoing test integrals. -/
def shiftedPrimitiveTest {A B : ℝ → ℝ} {r : ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0)) (hr : 0 < r)
    (c : ℝ) (M N : ℕ) : CompactBalance.TestFunction :=
  CompactBalanceLimit.cutoffTest N (fun x => approxPrimitive M A B r x + c)
    ((approxPrimitive_contDiff_two M hA hB hr).add contDiff_const).contDiffOn

theorem shifted_cutoff_generator_tendsto_ae {A B : ℝ → ℝ} {r : ℝ} {μ : Measure ℝ}
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (hμ : μ ≪ volume.restrict (Ioi 0))
    (F c : ℝ) (N : ℕ) :
    ∀ᵐ x ∂μ, Tendsto (fun M => GeneratorIdentity.generator F
      (shiftedPrimitiveTest hA hB hr c M N) x) atTop
      (𝓝 (GeneratorIdentity.generator F
        (fun y => SmoothCutoff.cutoff N y * (primitive A B r y + c)) x)) := by
  apply hμ.ae_le
  filter_upwards [(volume.restrict (Ioi (0 : ℝ))).ae_ne r] with x hx
  apply CompactBalanceLimit.cutoff_generator_tendsto F N
    (fun M => ((approxPrimitive_contDiff_two M hA hB hr).differentiable (by norm_num)).add_const c)
    ((primitive_differentiable hA hB hr hab).add_const c)
  · intro M
    rw [deriv_add_const', approxPrimitive_deriv M hA hB hr]
    exact (approxSlope_contDiff M hA hB hr).differentiable (by norm_num) x
  · simpa only [deriv_add_const'] using primitive_deriv_differentiableAt hA hB hr hab hx
  · exact (approxPrimitive_tendsto hA hB hr hab x).add_const c
  · simpa only [deriv_add_const'] using deriv_tendsto hA hB hr hab x
  · simpa only [deriv_add_const'] using second_deriv_tendsto hA hB hr hab hx

/-- Balance for an independently shifted primitive is proved from shifted
smooth tests, rather than assuming that individual constant shifts cancel. -/
theorem cutoff_shifted_primitive_balance
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {A B : ℝ → ℝ} {r : ℝ}
    (F : ℝ) (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (hbalance : CompactBalance.Satisfies F m n) (i : Label)
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (hμ : m i ≪ volume.restrict (Ioi 0)) (c : ℝ) (N : ℕ) :
    CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff N x * (primitive A B r x + c)) = 0 := by
  obtain ⟨K, hK, hbound⟩ := SmoothGlueBounds.exists_c2_bound hA hB hr hab
    (div_pos zero_lt_one (SmoothCutoff.scale_pos N)) (2 * SmoothCutoff.scale N)
  have hKc : 0 ≤ K + |c| := add_nonneg hK (abs_nonneg c)
  have hboundc : ∀ M x, x ∈ Icc (1 / SmoothCutoff.scale N) (2 * SmoothCutoff.scale N) →
      |approxPrimitive M A B r x + c| ≤ K + |c| ∧
      |deriv (fun y => approxPrimitive M A B r y + c) x| ≤ K + |c| ∧
      |deriv (deriv (fun y => approxPrimitive M A B r y + c)) x| ≤ K + |c| := by
    intro M x hx
    have hb := hbound M x hx
    refine ⟨(abs_add_le _ _).trans (add_le_add hb.1 le_rfl), ?_, ?_⟩
    · simpa only [deriv_add_const'] using hb.2.1.trans (le_add_of_nonneg_right (abs_nonneg c))
    · simpa only [deriv_add_const'] using hb.2.2.trans (le_add_of_nonneg_right (abs_nonneg c))
  obtain ⟨C, _, hC⟩ := CompactBalanceLimit.cutoff_generator_uniform_bound F N
    (fun M => ((approxPrimitive_contDiff_two M hA hB hr).differentiable (by norm_num)).add_const c)
    (fun M => ((approxPrimitive_contDiff_two M hA hB hr).add contDiff_const).contDiffOn) hboundc
  apply CompactBalanceLimit.labelBalance_of_test_limits F m n hbalance i
    (fun M => shiftedPrimitiveTest hA hB hr c M N) _ (K + |c|) C
  · exact CompactBalanceLimit.cutoff_value_uniform_bound N hKc
      (fun M x hx => (hboundc M x hx).1)
  · intro x
    exact ((approxPrimitive_tendsto hA hB hr hab x).add_const c).const_mul _
  · intro M
    exact Eventually.of_forall (hC M)
  · exact shifted_cutoff_generator_tendsto_ae hA hB hr hab hμ F c N

theorem cutoff_shifted_primitive_balance_of_gammaMarginal
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {A B : ℝ → ℝ} {r F : ℝ} (hF : 1 < F)
    (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ e, IsFiniteMeasure (n e)] (hmarginal : ∑ i, m i = GammaMeasure.law F)
    (hbalance : CompactBalance.Satisfies F m n) (i : Label)
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (c : ℝ) (N : ℕ) :
    CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff N x * (primitive A B r x + c)) = 0 := by
  have : ∀ i, IsFiniteMeasure (m i) := GammaOccupation.occupation_isFiniteMeasure hF m hmarginal
  exact cutoff_shifted_primitive_balance F m n hbalance i hA hB hr hab
    (MenuOccupationCertificate.occupation_absolutelyContinuous m hmarginal i) c N

theorem cutoff_shifted_primitive_balance_of_feasible
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    {A B : ℝ → ℝ} {r F : ℝ} {m : Label → Measure ℝ}
    {n : OccupationGap.Edge Label → Measure ℝ} (hF : 1 < F)
    (hf : BalancedOccupation.Feasible F m n) (i : Label)
    (hA : ContDiff ℝ 1 A) (hB : ContDiffOn ℝ 1 B (Ioi 0))
    (hr : 0 < r) (hab : A r = B r) (c : ℝ) (N : ℕ) :
    CompactBalance.labelBalance F m n i
      (fun x => SmoothCutoff.cutoff N x * (primitive A B r x + c)) = 0 := by
  have : ∀ e, IsFiniteMeasure (n e) := hf.switching_finite
  exact cutoff_shifted_primitive_balance_of_gammaMarginal hF m n (hf.marginal hF) hf.balance i
    hA hB hr hab c N

end Switching.SmoothGlueBalance
end
