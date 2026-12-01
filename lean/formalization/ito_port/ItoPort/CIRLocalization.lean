import ItoPort.CIRExitTimes
import ItoPort.CIRExitBounds

/-!
# Actual compact exits and the positive-state localization argument

The intervals are constructed from the initial state's Lyapunov value.
Their exit times and stopped states are the actual hitting/stopping operations.
Adaptedness and compact range give integrability of the stopped Lyapunov value.
A uniform expected Lyapunov bound then gives vanishing finite-horizon exit
probabilities and positivity of every state on a common probability-one event.

The stopped expectation estimate remains an explicit input: the general
variable-coefficient Itô formula required to derive it is not proved here.
The supplied process has continuous real-valued paths on all nonnegative times;
this module does not construct or glue local SDE solutions.
-/

noncomputable section

namespace ItoPort.CIRLocalization

open MeasureTheory Set Filter
open Switching.GammaLyapunov CIRExitTimes CIRExitBounds
open scoped Topology NNReal

def lower (x : ℝ) (n : ℕ) : ℝ := Real.exp (-(lyapunov x + (n : ℝ) + 1))
def upper (x : ℝ) (n : ℕ) : ℝ := 2 * (lyapunov x + (n : ℝ) + Real.log 2)

theorem lower_pos (x : ℝ) (n : ℕ) : 0 < lower x n := Real.exp_pos _

theorem initial_mem_interval {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x ∈ Ioo (lower x n) (upper x n) := by
  have hbounds := lyapunov_sublevel_bounds hx (le_refl (lyapunov x))
  constructor
  · apply lt_of_lt_of_le _ hbounds.1
    apply Real.exp_lt_exp.mpr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · dsimp [upper]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hbounds.2]

theorem lower_le_base {x : ℝ} (hx : 0 < x) (n : ℕ) :
    lower x n ≤ Real.exp (-((n : ℝ) + 1)) := by
  apply Real.exp_le_exp.mpr
  have hv := one_le_lyapunov hx
  linarith

theorem base_le_upper {x : ℝ} (hx : 0 < x) (n : ℕ) :
    2 * (((n : ℝ) + 1) - 1 + Real.log 2) ≤ upper x n := by
  have hv := one_le_lyapunov hx
  dsimp [upper]
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- Positivity and compact range bound `V` by the actual interval endpoints. -/
theorem stopped_lyapunov_integrable {a b : ℝ} (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Integrable (fun ω => lyapunov (stoppedState a b X T ω)) μ := by
  have hs := (stoppedState_stronglyAdapted a b hX hcont T).measurable.mono
    (𝓕.le T) le_rfl
  have hv : AEStronglyMeasurable (fun ω => lyapunov (stoppedState a b X T ω)) μ :=
    (hs.sub (Real.measurable_log.comp hs)).aestronglyMeasurable
  apply (integrable_const (b - Real.log a)).mono' hv
  apply Eventually.of_forall
  intro ω
  have hi := stoppedState_mem_Icc hcont (hinit ω) T
  have hy := ha.trans_le hi.1
  rw [Real.norm_eq_abs, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans
    (one_le_lyapunov hy))]
  have hl := Real.log_le_log ha hi.1
  dsimp [lyapunov]
  linarith [hi.2]

/-- The exit-boundary event is discharged from continuity; no boundary
property or stopped-state integrability is separately assumed. -/
theorem exit_probabilities_tendsto_zero {x L : ℝ} (hx : 0 < x)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω = x) (T : ℝ≥0)
    (hbound : ∀ n, (∫ ω, lyapunov (stoppedState (lower x n) (upper x n) X T ω) ∂μ) ≤ L) :
    Tendsto (fun n => μ.real {ω | exitTime (lower x n) (upper x n) X ω ≤
      (T : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  have hi : ∀ n ω, X 0 ω ∈ Ioo (lower x n) (upper x n) := by
    intro n ω
    rw [hinit ω]
    exact initial_mem_interval hx n
  apply CIRExitBounds.exit_probabilities_tendsto_zero
    (Y := fun n => stoppedState (lower x n) (upper x n) X T)
  · intro n
    exact Eventually.of_forall fun ω => stoppedState_pos (lower_pos x n) hcont
      ⟨(hi n ω).1.le, (hi n ω).2.le⟩ T
  · intro n
    exact stopped_lyapunov_integrable (lower_pos x n) hX hcont
      (fun ω => ⟨(hi n ω).1.le, (hi n ω).2.le⟩) T
  · exact hbound
  · intro n
    apply Eventually.of_forall
    intro ω hω
    rcases stoppedState_boundary_of_exit_le hcont (hi n ω) hω with hl | hu
    · exact Or.inl (hl.le.trans (lower_le_base hx n))
    · exact Or.inr ((base_le_upper hx n).trans hu.ge)

/-- Uniform stopped Lyapunov control at each finite horizon gives unbounded
actual localization times on one event, shared by all real horizons. -/
theorem localization_times_unbounded_ae {x : ℝ} (hx : 0 < x)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω = x)
    (hbound : ∀ m : ℕ, ∃ L : ℝ, ∀ n,
      (∫ ω, lyapunov (stoppedState (lower x n) (upper x n) X (m : ℝ≥0) ω) ∂μ) ≤ L) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n,
      (T : WithTop ℝ≥0) < exitTime (lower x n) (upper x n) X ω := by
  apply exit_times_unbounded_ae
  intro m
  obtain ⟨L, hL⟩ := hbound m
  exact exit_probabilities_tendsto_zero hx hX hcont hinit (m : ℝ≥0) hL

/-- Positivity at every time is a consequence of the actual localization
argument, on a common probability-one event. -/
theorem positive_paths_ae {x : ℝ} (hx : 0 < x)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω = x)
    (hbound : ∀ m : ℕ, ∃ L : ℝ, ∀ n,
      (∫ ω, lyapunov (stoppedState (lower x n) (upper x n) X (m : ℝ≥0) ω) ∂μ) ≤ L) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, 0 < X T ω := by
  filter_upwards [localization_times_unbounded_ae hx hX hcont hinit hbound] with ω hω
  intro T
  obtain ⟨n, hn⟩ := hω T
  exact (lower_pos x n).trans (inside_before_exit hn).1

end ItoPort.CIRLocalization
