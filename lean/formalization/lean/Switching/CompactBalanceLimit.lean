import Switching.CompactBalance
import Switching.SmoothCutoff
import Switching.CutoffGenerator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Closure of compact-test balance under bounded approximations

This is the limiting step used by the explicit bias smoothing construction.
Finite switching measures need only a uniform bound on the test functions.
Generator convergence is required almost everywhere for the occupation
measure, with a uniform bound. The concrete approximation modules supply
these hypotheses; this general lemma does not postulate a mollifier.
-/

noncomputable section
namespace Switching.CompactBalanceLimit
open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- Positive-half-line C2 regularity suffices after multiplication by a cutoff
whose support stays strictly inside that half-line. -/
def cutoffTest (N : ℕ) (u : ℝ → ℝ) (hu : ContDiffOn ℝ 2 u (Ioi 0)) :
    CompactBalance.TestFunction where
  toFun x := SmoothCutoff.cutoff N x * u x
  smooth := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport (SmoothCutoff.cutoff N)
    · exact (SmoothCutoff.cutoff_smooth N).contDiffAt.mul
        (hu.contDiffAt (isOpen_Ioi.mem_nhds (SmoothCutoff.cutoff_support_positive N hx)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change SmoothCutoff.cutoff N y = 0 at hy
      simp only [hy, zero_mul]
  compact := (SmoothCutoff.cutoff_hasCompactSupport N).mul_right
  positive := tsupport_mul_subset_left.trans (SmoothCutoff.cutoff_support_positive N)

theorem generator_zero_off_cutoff (F : ℝ) (N : ℕ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∉ tsupport (SmoothCutoff.cutoff N)) :
    GeneratorIdentity.generator F (fun y => SmoothCutoff.cutoff N y * u y) x = 0 := by
  have heq : (fun y => SmoothCutoff.cutoff N y * u y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    change SmoothCutoff.cutoff N y = 0 at hy
    simp only [hy, zero_mul]
  have hd : deriv (fun y => SmoothCutoff.cutoff N y * u y) x = 0 := by
    simpa only [deriv_const] using heq.deriv_eq
  have hdd : deriv (deriv (fun y => SmoothCutoff.cutoff N y * u y)) x = 0 := by
    simpa only [deriv_const, deriv_const'] using heq.deriv.deriv_eq
  simp only [GeneratorIdentity.generator, hd, hdd, mul_zero, add_zero]

theorem cutoff_value_uniform_bound (N : ℕ) {u : ℕ → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ M x, x ∈ Icc (1 / SmoothCutoff.scale N) (2 * SmoothCutoff.scale N) →
      |u M x| ≤ K) : ∀ M x, |SmoothCutoff.cutoff N x * u M x| ≤ K := by
  intro M x
  by_cases hx : x ∈ tsupport (SmoothCutoff.cutoff N)
  · rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (SmoothCutoff.cutoff_abs_le_one N x)
      (hu M x (SmoothCutoff.cutoff_support N hx)) (abs_nonneg _) zero_le_one
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero]
    exact hK

/-- A common C2 bound on the fixed positive compact support gives a uniform
bound on the actual generator of every cutoff approximation. -/
theorem cutoff_generator_uniform_bound (F : ℝ) (N : ℕ) {u : ℕ → ℝ → ℝ} {K : ℝ}
    (hu : ∀ M, Differentiable ℝ (u M))
    (hsmooth : ∀ M, ContDiffOn ℝ 2 (u M) (Ioi 0))
    (hbound : ∀ M x, x ∈ Icc (1 / SmoothCutoff.scale N) (2 * SmoothCutoff.scale N) →
      |u M x| ≤ K ∧ |deriv (u M) x| ≤ K ∧ |deriv (deriv (u M)) x| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M x,
      |GeneratorIdentity.generator F (fun y => SmoothCutoff.cutoff N y * u M y) x| ≤ C := by
  let g : ℝ → ℝ := fun x => (|1 - x| + |x / F|) * K +
    K * |GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x| +
    2 * |x / F| * |deriv (SmoothCutoff.cutoff N) x| * K
  have hg : Continuous g := by
    have hc := GammaStationarity.generator_continuous F (SmoothCutoff.cutoff_smooth N (n := 2))
    have hd := (SmoothCutoff.cutoff_smooth N (n := 1)).continuous_deriv le_rfl
    exact (((continuous_const.sub continuous_id).abs.add
      (continuous_id.div_const F).abs).mul continuous_const).add
      (continuous_const.mul hc.abs) |>.add
      (((continuous_const.mul (continuous_id.div_const F).abs).mul hd.abs).mul continuous_const)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    (s := Icc (1 / SmoothCutoff.scale N) (2 * SmoothCutoff.scale N))
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro M x
  by_cases hx : x ∈ tsupport (SmoothCutoff.cutoff N)
  · have hxpos := SmoothCutoff.cutoff_support_positive N hx
    have hxI := SmoothCutoff.cutoff_support N hx
    obtain ⟨hv, hd, hdd⟩ := hbound M x hxI
    have hu2 : DifferentiableAt ℝ (deriv (u M)) x :=
      (((hsmooth M).contDiffAt (isOpen_Ioi.mem_nhds hxpos)).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hformula := CutoffGenerator.generator_mul F
      ((SmoothCutoff.cutoff_smooth N (n := 1)).differentiable (by norm_num))
      (hu M) (SmoothCutoff.cutoff_second_hasDerivAt N x).differentiableAt hu2
    have hgu : |GeneratorIdentity.generator F (u M) x| ≤ (|1 - x| + |x / F|) * K := by
      calc
        _ ≤ |(1 - x) * deriv (u M) x| + |(x / F) * deriv (deriv (u M)) x| := abs_add_le _ _
        _ = |1 - x| * |deriv (u M) x| + |x / F| * |deriv (deriv (u M)) x| := by
          rw [abs_mul, abs_mul]
        _ ≤ |1 - x| * K + |x / F| * K := add_le_add
          (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hdd (abs_nonneg _))
        _ = _ := by ring
    have ha : |SmoothCutoff.cutoff N x * GeneratorIdentity.generator F (u M) x| ≤
        (|1 - x| + |x / F|) * K := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (SmoothCutoff.cutoff_abs_le_one N x) hgu
        (abs_nonneg _) zero_le_one
    have hb : |u M x * GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x| ≤
        K * |GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
    have hc : |2 * (x / F) * deriv (SmoothCutoff.cutoff N) x * deriv (u M) x| ≤
        2 * |x / F| * |deriv (SmoothCutoff.cutoff N) x| * K := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    have ht : |GeneratorIdentity.generator F (fun y => SmoothCutoff.cutoff N y * u M y) x| ≤
        g x := by
      rw [hformula]
      apply (abs_add_le _ _).trans
      exact add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc
    exact ht.trans ((le_abs_self (g x)).trans ((hB x hxI).trans (le_max_left _ _)))
  · rw [generator_zero_off_cutoff F N (u M) hx, abs_zero]
    exact le_max_right _ _

theorem cutoff_tendsto_of_pos (N : ℕ) {u : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    (hu : ∀ x, 0 < x → Tendsto (fun M => u M x) atTop (𝓝 (h x))) (x : ℝ) :
    Tendsto (fun M => SmoothCutoff.cutoff N x * u M x) atTop
      (𝓝 (SmoothCutoff.cutoff N x * h x)) := by
  by_cases hx : 0 < x
  · exact (hu x hx).const_mul _
  · have hz : SmoothCutoff.cutoff N x = 0 := SmoothCutoff.cutoff_zero_left
      ((le_of_not_gt hx).trans (div_pos zero_lt_one (SmoothCutoff.scale_pos N)).le)
    simp only [hz, zero_mul]
    exact tendsto_const_nhds

theorem cutoff_generator_tendsto (F : ℝ) (N : ℕ) {u : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {x : ℝ}
    (hu : ∀ M, Differentiable ℝ (u M)) (hh : Differentiable ℝ h)
    (hu' : ∀ M, DifferentiableAt ℝ (deriv (u M)) x)
    (hh' : DifferentiableAt ℝ (deriv h) x)
    (hv : Tendsto (fun M => u M x) atTop (𝓝 (h x)))
    (hd : Tendsto (fun M => deriv (u M) x) atTop (𝓝 (deriv h x)))
    (hdd : Tendsto (fun M => deriv (deriv (u M)) x) atTop (𝓝 (deriv (deriv h) x))) :
    Tendsto (fun M => GeneratorIdentity.generator F (fun y => SmoothCutoff.cutoff N y * u M y) x)
      atTop (𝓝 (GeneratorIdentity.generator F (fun y => SmoothCutoff.cutoff N y * h y) x)) := by
  have hc := (SmoothCutoff.cutoff_smooth N (n := 1)).differentiable (by norm_num)
  have hc' := (SmoothCutoff.cutoff_second_hasDerivAt N x).differentiableAt
  have hA : Tendsto (fun M => GeneratorIdentity.generator F (u M) x) atTop
      (𝓝 (GeneratorIdentity.generator F h x)) := (hd.const_mul (1 - x)).add (hdd.const_mul (x / F))
  have hall := ((hA.const_mul (SmoothCutoff.cutoff N x)).add
    (hv.mul_const (GeneratorIdentity.generator F (SmoothCutoff.cutoff N) x))).add
    (hd.const_mul (2 * (x / F) * deriv (SmoothCutoff.cutoff N) x))
  simpa only [CutoffGenerator.generator_mul F hc (hu _) hc' (hu' _),
    CutoffGenerator.generator_mul F hc hh hc' hh'] using hall

theorem integral_tendsto_of_uniform_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ}
    (hf : ∀ N, AEStronglyMeasurable (f N) μ)
    (hb : ∀ N, ∀ᵐ x ∂μ, |f N x| ≤ B)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun N => f N x) atTop (𝓝 (g x))) :
    Tendsto (fun N => ∫ x, f N x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ : ℝ => B) hf (integrable_const B)
  · intro N
    simpa only [Real.norm_eq_abs] using hb N
  · exact hl

theorem labelBalance_of_test_limits {Label : Type*} [Fintype Label] [DecidableEq Label]
    (F : ℝ) (m : Label → Measure ℝ) (n : OccupationGap.Edge Label → Measure ℝ)
    [∀ i, IsFiniteMeasure (m i)] [∀ e, IsFiniteMeasure (n e)]
    (hbalance : CompactBalance.Satisfies F m n) (i : Label)
    (φ : ℕ → CompactBalance.TestFunction) (h : ℝ → ℝ)
    (B C : ℝ) (hbound : ∀ N x, |φ N x| ≤ B)
    (hlimit : ∀ x, Tendsto (fun N => φ N x) atTop (𝓝 (h x)))
    (hAbound : ∀ N, ∀ᵐ x ∂m i, |GeneratorIdentity.generator F (φ N) x| ≤ C)
    (hAlimit : ∀ᵐ x ∂m i, Tendsto (fun N => GeneratorIdentity.generator F (φ N) x)
      atTop (𝓝 (GeneratorIdentity.generator F h x))) :
    CompactBalance.labelBalance F m n i h = 0 := by
  have hr := integral_tendsto_of_uniform_bound
    (fun N => (GammaStationarity.generator_continuous F (φ N).smooth).aestronglyMeasurable)
    hAbound hAlimit
  have hs (e : OccupationGap.Edge Label) :
      Tendsto (fun N => ∫ x, φ N x ∂n e) atTop (𝓝 (∫ x, h x ∂n e)) :=
    integral_tendsto_of_uniform_bound
      (fun N => (φ N).smooth.continuous.aestronglyMeasurable)
      (fun N => Eventually.of_forall (hbound N)) (Eventually.of_forall hlimit)
  have hi : Tendsto (fun N => ∑ e : OccupationGap.Edge Label,
        if e.val.2 = i then ∫ x, φ N x ∂n e else 0) atTop
      (𝓝 (∑ e : OccupationGap.Edge Label, if e.val.2 = i then ∫ x, h x ∂n e else 0)) := by
    apply tendsto_finsetSum Finset.univ
    intro e _
    by_cases he : e.val.2 = i
    · simpa only [he, ite_true] using hs e
    · simp only [he, ite_false]
      exact tendsto_const_nhds
  have ho : Tendsto (fun N => ∑ e : OccupationGap.Edge Label,
        if e.val.1 = i then ∫ x, φ N x ∂n e else 0) atTop
      (𝓝 (∑ e : OccupationGap.Edge Label, if e.val.1 = i then ∫ x, h x ∂n e else 0)) := by
    apply tendsto_finsetSum Finset.univ
    intro e _
    by_cases he : e.val.1 = i
    · simpa only [he, ite_true] using hs e
    · simp only [he, ite_false]
      exact tendsto_const_nhds
  have hlim : Tendsto (fun N => CompactBalance.labelBalance F m n i (φ N))
      atTop (𝓝 (CompactBalance.labelBalance F m n i h)) := (hr.add hi).sub ho
  have hz : Tendsto (fun N => CompactBalance.labelBalance F m n i (φ N))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [hbalance i] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  exact tendsto_nhds_unique hlim hz

end Switching.CompactBalanceLimit
end
