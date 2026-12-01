import ItoPort.CIRLocalization
import ItoPort.ClippedCompatibility
import ItoPort.FiniteHorizonContinuation

/-!
# An actual compatible family of clipped CIR solutions on a fixed horizon

For each canonical interval `[lower x n, upper x n]`, choose an actual finite-
horizon solution constructed by Picard continuation. The intervals expand and
contain the positive initial point strictly. Compatibility proves that two
members agree up to the smaller member's own exit, and that their own exit
times capped at the fixed horizon are increasing on one common event.

No exit estimate, unbounded-exit assertion, positive unclipped solution, or
all-time stochastic equation is assumed or constructed here.
-/

noncomputable section

namespace ItoPort.CIRClippingFamily

open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalCoefficients CIRLocalization ClippedCoefficientComparison
open MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal

theorem lower_antitone (x : ℝ) : Antitone (lower x) := by
  intro n m hnm
  apply Real.exp_le_exp.mpr
  have hcast : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  linarith

theorem upper_monotone (x : ℝ) : Monotone (upper x) := by
  intro n m hnm
  dsimp only [upper]
  have hcast : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  linarith

theorem interval_subset {x : ℝ} {n m : ℕ} (hnm : n ≤ m) :
    Icc (lower x n) (upper x n) ⊆ Icc (lower x m) (upper x m) := by
  intro y hy
  exact ⟨(lower_antitone x hnm).trans hy.1, hy.2.trans (upper_monotone x hnm)⟩

theorem interval_nonempty {x : ℝ} (hx : 0 < x) (n : ℕ) :
    lower x n < upper x n :=
  (initial_mem_interval hx n).1.trans (initial_mem_interval hx n).2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous (fun t => B t ω))
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x) (T : ℝ≥0)

/-- The actual chosen solution at the `n`-th canonical clipping interval.
Existence comes from finite Picard continuation, without a localization assumption. -/
def solution (n : ℕ) :
    FiniteHorizonSolution.Solution (μ := μ) T hBmeas
      (clippedDrift (lower x n) (upper x n))
      (clippedDiffusion F (lower x n) (upper x n)) x :=
  Classical.choice (FiniteHorizonContinuation.exists_clipped_solution
    hB hBmeas hBcont x T (lt_trans zero_lt_one hF) (lower_pos x n)
    (interval_nonempty hx n).le)

local notation "S" => solution hB hBmeas hBcont F x hF hx T

include hB hBcont hF hx in
/-- All chosen objects are genuine solutions with their original actual Itô classes. -/
theorem family_nonempty :
    Nonempty ((n : ℕ) → FiniteHorizonSolution.Solution (μ := μ) T hBmeas
      (clippedDrift (lower x n) (upper x n))
      (clippedDiffusion F (lower x n) (upper x n)) x) :=
  ⟨S⟩

/-- The own canonical-interval exit of the chosen `n`-th solution. -/
def exit (n : ℕ) : Ω → WithTop ℝ≥0 :=
  CIRExitTimes.exitTime (lower x n) (upper x n) (S n).process

local notation "τ" => exit hB hBmeas hBcont F x hF hx T

/-- The actual exit capped at the fixed construction horizon. -/
def cappedExit (n : ℕ) : Ω → ℝ≥0 :=
  StoppingApproximation.cap T (τ n)

local notation "cτ" => cappedExit hB hBmeas hBcont F x hF hx T

theorem initial_mem (n : ℕ) (ω : Ω) :
    (S n).process 0 ω ∈ Ioo (lower x n) (upper x n) := by
  rw [(S n).initial ω]
  exact initial_mem_interval hx n

theorem exit_isStoppingTime (n : ℕ) :
    IsStoppingTime (augFiltration (μ := μ) hBmeas) (τ n) :=
  CIRExitTimes.exitTime_isStoppingTime (lower x n) (upper x n)
    (S n).adapted (S n).continuous

theorem cappedExit_isStoppingTime (n : ℕ) :
    IsStoppingTime (augFiltration (μ := μ) hBmeas)
      (fun ω => (cτ n ω : WithTop ℝ≥0)) :=
  StoppingApproximation.cap_isStoppingTime _ T (exit_isStoppingTime
    hB hBmeas hBcont F x hF hx T n)

/-- Both solutions have the same exit from the inner interval, after capping at `T`. -/
theorem inner_capped_exit_eq {n m : ℕ} (hnm : n ≤ m) :
    cτ n =ᵐ[μ]
      StoppingApproximation.cap T
        (CIRExitTimes.exitTime (lower x n) (upper x n) (S m).process) := by
  exact ClippedCompatibility.capped_exit_eq (lower x n) (upper x n) (S n) (S m)
    hB hBcont (lt_trans zero_lt_one hF) (lower_pos x n)
    le_rfl le_rfl (lower_antitone x hnm) (upper_monotone x hnm)
    ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩

/-- The minimum-exit restriction is removed using actual capped exit agreement:
the paths agree until the inner member's own exit, including its endpoint. -/
theorem eq_until_inner_exit {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) ≤ τ n ω →
      (S n).process t ω = (S m).process t ω := by
  have heq := ClippedCompatibility.eq_until_commonExit
    (lower x n) (upper x n) (S n) (S m)
    hB hBcont (lt_trans zero_lt_one hF) (lower_pos x n)
    le_rfl le_rfl (lower_antitone x hnm) (upper_monotone x hnm)
    ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩
  filter_upwards [heq, inner_capped_exit_eq hB hBmeas hBcont F x hF hx T hnm]
    with ω hω hcap t ht htn
  have htc : (t : WithTop ℝ≥0) ≤ (cτ n ω : WithTop ℝ≥0) := by
    change (t : WithTop ℝ≥0) ≤ (StoppingApproximation.cap T (τ n) ω : WithTop ℝ≥0)
    rw [StoppingApproximation.coe_cap]
    exact le_min htn (WithTop.coe_le_coe.mpr ht)
  rw [hcap] at htc
  rw [StoppingApproximation.coe_cap] at htc
  have htm : (t : WithTop ℝ≥0) ≤
      CIRExitTimes.exitTime (lower x n) (upper x n) (S m).process ω :=
    htc.trans (min_le_left _ _)
  exact hω t ht (le_min htn htm)

/-- Stopping both members at the inner member's actual exit gives the same paths
throughout the prescribed horizon. -/
theorem stopped_eq_at_inner_exit {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      stoppedProcess (S n).process (τ n) t ω =
        stoppedProcess (S m).process (τ n) t ω := by
  filter_upwards [eq_until_inner_exit hB hBmeas hBcont F x hF hx T hnm] with ω hω t ht
  have hct : StoppingApproximation.cap t (τ n) ω ≤ T :=
    (StoppingApproximation.cap_le t (τ n) ω).trans ht
  have hcn : (StoppingApproximation.cap t (τ n) ω : WithTop ℝ≥0) ≤ τ n ω := by
    rw [StoppingApproximation.coe_cap]
    exact min_le_left _ _
  have heq := hω (StoppingApproximation.cap t (τ n) ω) hct hcn
  simpa only [stoppedProcess, StoppingApproximation.cap, min_comm] using heq

/-- Pairwise monotonicity concerns each solution's own exit from its own interval. -/
theorem cappedExit_mono_pair {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂μ, cτ n ω ≤ cτ m ω := by
  filter_upwards [inner_capped_exit_eq hB hBmeas hBcont F x hF hx T hnm] with ω hcap
  rw [hcap]
  apply WithTop.coe_le_coe.mp
  rw [StoppingApproximation.coe_cap]
  change _ ≤ (StoppingApproximation.cap T (τ m) ω : WithTop ℝ≥0)
  rw [StoppingApproximation.coe_cap]
  exact min_le_min_right _ (CIRExitTimes.exitTime_mono
    (X := (S m).process) (lower_antitone x hnm) (upper_monotone x hnm) ω)

/-- All own capped exit times increase simultaneously on one probability-one event. -/
theorem cappedExit_mono :
    ∀ᵐ ω ∂μ, Monotone (fun n => cτ n ω) := by
  have hpair : ∀ n m : ℕ, ∀ᵐ ω ∂μ, n ≤ m → cτ n ω ≤ cτ m ω := by
    intro n m
    by_cases hnm : n ≤ m
    · filter_upwards [cappedExit_mono_pair hB hBmeas hBcont F x hF hx T hnm]
        with ω hω using fun _ => hω
    · exact ae_of_all μ fun _ h => (hnm h).elim
  filter_upwards [ae_all_iff.mpr fun n => ae_all_iff.mpr (hpair n)] with ω hω
  exact fun n m hnm => hω n m hnm

/-- Countably many compatibility identities share one event, without assuming
that any member stays inside its interval up to the horizon. -/
theorem compatible_ae :
    ∀ᵐ ω ∂μ, ∀ n m : ℕ, n ≤ m → ∀ t : ℝ≥0, t ≤ T →
      (t : WithTop ℝ≥0) ≤ τ n ω → (S n).process t ω = (S m).process t ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases hnm : n ≤ m
  · filter_upwards [eq_until_inner_exit hB hBmeas hBcont F x hF hx T hnm]
      with ω hω using fun _ => hω
  · exact ae_of_all μ fun _ h => (hnm h).elim

end ItoPort.CIRClippingFamily
