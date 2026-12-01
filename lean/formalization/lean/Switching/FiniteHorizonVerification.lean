import Switching.ExpectedBiasBoundary
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# The expectation and long-run steps after a switched Ito decomposition

We prove the finite-jump algebra, integrate a pathwise decomposition with
mean-zero noise, and remove an expected terminal bias. The long-run upper
bound uses EReal so that a payoff tending to minus infinity is not assigned
a spurious real liminf.

The decomposition, integrated drift bound, noise integrability and zero mean
are explicit inputs. In particular, no Ito formula or CIR solution is proved
here, and this is not yet the manuscript's global verification lemma.
Expected infinite switch counts also require a separate extended objective.
-/

noncomputable section
namespace Switching.FiniteHorizonVerification
open MeasureTheory Filter
open scoped Topology BigOperators

theorem finite_jump_bound {n : ℕ} {jump : Fin n → ℝ} {cost : ℝ}
    (h : ∀ j, jump j ≤ cost) : ∑ j, jump j ≤ cost * n := by
  calc
    ∑ j, jump j ≤ ∑ _j : Fin n, cost := Finset.sum_le_sum fun j _ => h j
    _ = cost * n := by simp [mul_comm]

theorem payoff_le_of_decomposition {n : ℕ} {jump : Fin n → ℝ}
    {initial terminal drift running noise cost g T : ℝ}
    (hdecomp : terminal = initial + drift + ∑ j, jump j + noise)
    (hdrift : drift + running ≤ g * T)
    (hjump : ∀ j, jump j ≤ cost) :
    running - cost * n ≤ g * T + initial - terminal + noise := by
  have hj := finite_jump_bound hjump
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem expected_payoff_le {N : Ω → ℕ} {jump : (ω : Ω) → Fin (N ω) → ℝ}
    {terminal drift running noise : Ω → ℝ} {initial cost g T : ℝ}
    (hterminal : Integrable terminal μ) (hrunning : Integrable running μ)
    (hN : Integrable (fun ω => (N ω : ℝ)) μ) (hnoise : Integrable noise μ)
    (hzero : (∫ ω, noise ω ∂μ) = 0)
    (hdecomp : ∀ᵐ ω ∂μ,
      terminal ω = initial + drift ω + ∑ j, jump ω j + noise ω)
    (hdrift : ∀ᵐ ω ∂μ, drift ω + running ω ≤ g * T)
    (hjump : ∀ᵐ ω ∂μ, ∀ j, jump ω j ≤ cost) :
    (∫ ω, running ω - cost * N ω ∂μ) ≤ g * T + initial - ∫ ω, terminal ω ∂μ := by
  have hpath : ∀ᵐ ω ∂μ, running ω - cost * N ω ≤
      g * T + initial - terminal ω + noise ω := by
    filter_upwards [hdecomp, hdrift, hjump] with ω hd hr hj
    exact payoff_le_of_decomposition hd hr hj
  have hu : Integrable (fun ω => g * T + initial - terminal ω) μ :=
    (integrable_const _).sub hterminal
  have hh := integral_mono_ae (hrunning.sub (hN.const_mul cost)) (hu.add hnoise) hpath
  change (∫ ω, running ω - cost * N ω ∂μ) ≤
    ∫ ω, (g * T + initial - terminal ω) + noise ω ∂μ at hh
  rw [integral_add hu hnoise, integral_sub (integrable_const _) hterminal, hzero] at hh
  simpa using hh

/-- A quantitative boundary term gives an eventual upper bound at every
epsilon, without assuming that expected average payoff converges. -/
theorem eventually_average_lt {J boundary : ℝ → ℝ} {g : ℝ}
    (hfinite : ∀ T, 0 < T → J T ≤ g * T + boundary T)
    (hboundary : Tendsto (fun T => boundary T / T) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, J T / T < g + ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hboundary.eventually (eventually_lt_nhds hε)] with T hT hb
  have hj := div_le_div_of_nonneg_right (hfinite T hT) hT.le
  have he : (g * T + boundary T) / T = g + boundary T / T := by
    rw [add_div, mul_div_cancel_right₀ g hT.ne']
  rw [he] at hj
  linarith

/-- The upper bound retains a possible minus-infinite long-run payoff. -/
theorem limsup_average_le {J boundary : ℝ → ℝ} {g : ℝ}
    (hfinite : ∀ T, 0 < T → J T ≤ g * T + boundary T)
    (hboundary : Tendsto (fun T => boundary T / T) atTop (𝓝 0)) :
    limsup (fun T => ((J T / T : ℝ) : EReal)) atTop ≤ (g : EReal) := by
  have hu : Tendsto (fun T => g + boundary T / T) atTop (𝓝 g) := by
    simpa only [add_zero] using tendsto_const_nhds.add hboundary
  have he : Tendsto (fun T => ((g + boundary T / T : ℝ) : EReal)) atTop (𝓝 (g : EReal)) :=
    EReal.tendsto_coe.mpr hu
  rw [← he.limsup_eq]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hj := div_le_div_of_nonneg_right (hfinite T hT) hT.le
  have hcancel : (g * T + boundary T) / T = g + boundary T / T := by
    rw [add_div, mul_div_cancel_right₀ g hT.ne']
  rw [hcancel] at hj
  exact_mod_cast hj

theorem liminf_average_le {J boundary : ℝ → ℝ} {g : ℝ}
    (hfinite : ∀ T, 0 < T → J T ≤ g * T + boundary T)
    (hboundary : Tendsto (fun T => boundary T / T) atTop (𝓝 0)) :
    liminf (fun T => ((J T / T : ℝ) : EReal)) atTop ≤ (g : EReal) :=
  (liminf_le_limsup).trans (limsup_average_le hfinite hboundary)

/-- Remove the boundary term from a finite-horizon verification inequality.
That inequality remains an explicit obligation for the future Ito proof. -/
theorem liminf_average_le_of_moment_bound {J : ℝ → ℝ} {X Y : ℝ → Ω → ℝ}
    {K C g initial : ℝ}
    (hK : 0 ≤ K) (hX : ∀ T, 0 ≤ T → Integrable (X T) μ)
    (hY : ∀ T, 0 ≤ T → AEStronglyMeasurable (Y T) μ)
    (hb : ∀ T, 0 ≤ T → ∀ᵐ ω ∂μ, |Y T ω| ≤ K * (1 + X T ω))
    (hm : ∀ T, 0 ≤ T → (∫ ω, X T ω ∂μ) ≤ C)
    (hfinite : ∀ T, 0 < T → J T ≤ g * T + initial - ∫ ω, Y T ω ∂μ) :
    liminf (fun T => ((J T / T : ℝ) : EReal)) atTop ≤ (g : EReal) := by
  apply liminf_average_le (boundary := fun T => initial - ∫ ω, Y T ω ∂μ)
  · intro T hT
    simpa only [add_sub_assoc] using hfinite T hT
  · exact ExpectedBiasBoundary.expected_boundary_tendsto_zero hK hX hY hb hm initial

end Switching.FiniteHorizonVerification
end
