import ItoPort.CIRClippingFamily

/-!
# Conditional localization of the actual finite-horizon clipping family

Each state and exit here belongs to a member constructed by
`CIRClippingFamily.solution`. Compact stopped range gives integrability of its
Lyapunov value, and the actual attained exit boundary gives the Markov estimate.

The uniform stopped expectation bound `E[V(Xⁿ_{T∧τₙ})] ≤ V(x) + 2T` is an
explicit, unresolved input. Conditional on that input, the actual exit
probabilities tend to zero and eventually every sufficiently large member
stays inside its interval throughout `[0,T]`. Compatibility then gives eventual
pathwise stability and positivity on this fixed horizon.

Strict nonexit is proved with actual exit times and boundary attainment, not
inferred from equality or monotonicity of capped times. No unclipped process or
all-time positivity theorem is asserted.
-/

noncomputable section

namespace ItoPort.CIRFamilyLocalization

open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalization CIRExitTimes CIRClippingFamily
open Switching.GammaLyapunov
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous (fun t => B t ω))
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x) (T : ℝ≥0)

local notation "S" => CIRClippingFamily.solution hB hBmeas hBcont F x hF hx T
local notation "τ" => CIRClippingFamily.exit hB hBmeas hBcont F x hF hx T

/-- The actual stopped state of the `n`-th constructed solution. -/
def stopped (n : ℕ) : Ω → ℝ :=
  stoppedState (lower x n) (upper x n) (S n).process T

local notation "Y" => stopped hB hBmeas hBcont F x hF hx T

theorem stopped_pos (n : ℕ) (ω : Ω) : 0 < Y n ω :=
  CIRExitTimes.stoppedState_pos (lower_pos x n) (S n).continuous
    ⟨(CIRClippingFamily.initial_mem hB hBmeas hBcont F x hF hx T n ω).1.le,
      (CIRClippingFamily.initial_mem hB hBmeas hBcont F x hF hx T n ω).2.le⟩ T

/-- Integrability is derived for each actual stopped family member. -/
theorem stopped_lyapunov_integrable (n : ℕ) :
    Integrable (fun ω => lyapunov (Y n ω)) μ :=
  CIRLocalization.stopped_lyapunov_integrable (lower_pos x n)
    (S n).adapted (S n).continuous
    (fun ω =>
      ⟨(CIRClippingFamily.initial_mem hB hBmeas hBcont F x hF hx T n ω).1.le,
        (CIRClippingFamily.initial_mem hB hBmeas hBcont F x hF hx T n ω).2.le⟩) T

/-- The actual event `τₙ ≤ T`, including equality at `T`, forces the coercive boundary bound. -/
theorem exit_boundary_coercive (n : ℕ) (ω : Ω)
    (hτ : τ n ω ≤ (T : WithTop ℝ≥0)) :
    Y n ω ≤ Real.exp (-((n : ℝ) + 1)) ∨
      2 * (((n : ℝ) + 1) - 1 + Real.log 2) ≤ Y n ω := by
  rcases stoppedState_boundary_of_exit_le (S n).continuous
      (CIRClippingFamily.initial_mem hB hBmeas hBcont F x hF hx T n ω) hτ with hl | hu
  · exact Or.inl (hl.le.trans (lower_le_base hx n))
  · exact Or.inr ((base_le_upper hx n).trans hu.ge)

/-- The missing expectation estimate implies an explicit actual exit-probability bound. -/
theorem exit_probability_le
    (hbound : ∀ n, (∫ ω, lyapunov (Y n ω) ∂μ) ≤ lyapunov x + 2 * (T : ℝ))
    (n : ℕ) :
    μ.real {ω | τ n ω ≤ (T : WithTop ℝ≥0)} ≤
      (lyapunov x + 2 * (T : ℝ)) / ((n : ℝ) + 1) :=
  CIRExitBounds.exit_probability_le (by positivity)
    (ae_of_all μ (stopped_pos hB hBmeas hBcont F x hF hx T n))
    (stopped_lyapunov_integrable hB hBmeas hBcont F x hF hx T n)
    (hbound n)
    (ae_of_all μ fun ω hω =>
      exit_boundary_coercive hB hBmeas hBcont F x hF hx T n ω hω)

/-- Conditional vanishing of the probabilities of actual finite-horizon exits. -/
theorem exit_probabilities_tendsto_zero
    (hbound : ∀ n, (∫ ω, lyapunov (Y n ω) ∂μ) ≤ lyapunov x + 2 * (T : ℝ)) :
    Tendsto (fun n => μ.real {ω | τ n ω ≤ (T : WithTop ℝ≥0)}) atTop (𝓝 0) :=
  CIRExitBounds.exit_probabilities_tendsto_zero
    (fun n => ae_of_all μ (stopped_pos hB hBmeas hBcont F x hF hx T n))
    (stopped_lyapunov_integrable hB hBmeas hBcont F x hF hx T)
    hbound
    (fun n => ae_of_all μ fun ω hω =>
      exit_boundary_coercive hB hBmeas hBcont F x hF hx T n ω hω)

/-- At least one actual family member avoids exit strictly past the horizon. -/
theorem exists_no_exit_ae
    (hbound : ∀ n, (∫ ω, lyapunov (Y n ω) ∂μ) ≤ lyapunov x + 2 * (T : ℝ)) :
    ∀ᵐ ω ∂μ, ∃ n, (T : WithTop ℝ≥0) < τ n ω := by
  have hnull := CIRExitBounds.all_exits_null
    (exit_probabilities_tendsto_zero hB hBmeas hBcont F x hF hx T hbound)
  have hnot : ∀ᵐ ω ∂μ, ¬ ∀ n, τ n ω ≤ (T : WithTop ℝ≥0) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_forall, mem_ofPred_eq] using hnull
  simpa only [not_forall, not_le] using hnot

/-- Compatibility makes strict actual nonexit upward closed.
This theorem needs no Lyapunov expectation estimate. -/
theorem no_exit_upward_ae :
    ∀ᵐ ω ∂μ, ∀ n m : ℕ, n ≤ m →
      (T : WithTop ℝ≥0) < τ n ω → (T : WithTop ℝ≥0) < τ m ω := by
  filter_upwards [CIRClippingFamily.compatible_ae hB hBmeas hBcont F x hF hx T]
    with ω hcompat n m hnm hn
  by_contra hnot
  have hm : τ m ω ≤ (T : WithTop ℝ≥0) := le_of_not_gt hnot
  have hfinite : τ m ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hm
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hsT : s ≤ T := by
    apply WithTop.coe_le_coe.mp
    rw [hs]
    exact hm
  have hsn : (s : WithTop ℝ≥0) < τ n ω :=
    (WithTop.coe_le_coe.mpr hsT).trans_lt hn
  have heq := hcompat n m hnm s hsT hsn.le
  have hin : (S n).process s ω ∈ Ioo (lower x n) (upper x n) :=
    inside_before_exit hsn
  have hout : (S m).process s ω ∈ boundaryTarget (lower x m) (upper x m) :=
    finite_exit_mem (S m).continuous hs.symm
  rw [← heq] at hout
  rcases hout with hl | hu
  · exact (not_le_of_gt hin.1) (hl.trans (lower_antitone x hnm))
  · exact (not_le_of_gt hin.2) ((upper_monotone x hnm).trans hu)

/-- Conditional on the uniform stopped expectation estimate, all sufficiently
large actual exits lie strictly after the fixed horizon, on one common event. -/
theorem eventually_no_exit_ae
    (hbound : ∀ n, (∫ ω, lyapunov (Y n ω) ∂μ) ≤ lyapunov x + 2 * (T : ℝ)) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (T : WithTop ℝ≥0) < τ n ω := by
  filter_upwards [exists_no_exit_ae hB hBmeas hBcont F x hF hx T hbound,
    no_exit_upward_ae hB hBmeas hBcont F x hF hx T] with ω hex hup
  obtain ⟨N, hN⟩ := hex
  exact ⟨N, fun n hn => hup N n hn hN⟩

/-- The conditional stable tail of the family remains in a single positive
canonical interval for the whole fixed horizon. -/
theorem eventually_stable_in_interval_ae
    (hbound : ∀ n, (∫ ω, lyapunov (Y n ω) ∂μ) ≤ lyapunov x + 2 * (T : ℝ)) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℝ≥0, t ≤ T →
      (S n).process t ω = (S N).process t ω ∧
        (S n).process t ω ∈ Ioo (lower x N) (upper x N) := by
  filter_upwards [eventually_no_exit_ae hB hBmeas hBcont F x hF hx T hbound,
    CIRClippingFamily.compatible_ae hB hBmeas hBcont F x hF hx T]
    with ω hnoexit hcompat
  obtain ⟨N, hN⟩ := hnoexit
  refine ⟨N, ?_⟩
  intro n hn t ht
  have htN : (t : WithTop ℝ≥0) < τ N ω :=
    (WithTop.coe_le_coe.mpr ht).trans_lt (hN N le_rfl)
  have heq := hcompat N n hn t ht htN.le
  refine ⟨heq.symm, ?_⟩
  rw [← heq]
  exact inside_before_exit htN

/-- Positivity of the eventually stable family states is conditional on the
explicit stopped expectation bound; this does not construct an unclipped process. -/
theorem eventually_stable_positive_ae
    (hbound : ∀ n, (∫ ω, lyapunov (Y n ω) ∂μ) ≤ lyapunov x + 2 * (T : ℝ)) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℝ≥0, t ≤ T →
      (S n).process t ω = (S N).process t ω ∧ 0 < (S n).process t ω := by
  filter_upwards [
    eventually_stable_in_interval_ae hB hBmeas hBcont F x hF hx T hbound] with ω hω
  obtain ⟨N, hN⟩ := hω
  refine ⟨N, ?_⟩
  intro n hn t ht
  have h := hN n hn t ht
  exact ⟨h.1, (lower_pos x N).trans h.2.1⟩

end ItoPort.CIRFamilyLocalization
