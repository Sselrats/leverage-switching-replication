import ItoPort.AllTimeClippedSolution
import ItoPort.CIRClippingFamily

/-!
# One all-time family of actual clipped CIR paths and their own exits

The processes are actual all-time solutions on the canonical expanding clipping
intervals. Finite-prefix compatibility is applied to their genuine frozen finite
solutions and then intersected over integer horizons. This gives a single family
of actual exit times, without a construction-horizon parameter, and one event on
which the own exits are increasing and paths agree through every inner exit.

No nonlinear Itô formula, Lyapunov expectation estimate, exit-probability decay,
unbounded-exit statement, or unclipped CIR existence is assumed or concluded.
-/

noncomputable section

namespace ItoPort.CIRGlobalClippingFamily

open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalCoefficients CIRLocalization ClippedCoefficientComparison
open AllTimeClippedSolution
open MathFin.ItoIntegralCLM MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- Exit caps depend only on the paths up to the capping time. -/
theorem cap_exit_eq_of_prefix_eq {X Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous fun t => X t ω) (hY : ∀ ω, Continuous fun t => Y t ω)
    (a b : ℝ) (T : ℝ≥0) (ω : Ω) (heq : ∀ t ≤ T, X t ω = Y t ω) :
    StoppingApproximation.cap T (CIRExitTimes.exitTime a b X) ω =
      StoppingApproximation.cap T (CIRExitTimes.exitTime a b Y) ω := by
  apply ExitTimeAgreement.cap_exitTime_eq_of_stopped_eq hX hY T ω
  intro t ht
  have he := heq (StoppingApproximation.cap t (commonExit a b X Y) ω)
    ((StoppingApproximation.cap_le t _ ω).trans ht)
  simpa only [stoppedProcess, StoppingApproximation.cap, min_comm] using he

/-- Freezing a global solution at `T` preserves every exit cap at `T`. -/
theorem cap_exit_toFinite {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x : ℝ}
    (S : GlobalSolution (μ := μ) hBmeas b σ x) (a c : ℝ) (T : ℝ≥0) (ω : Ω) :
    StoppingApproximation.cap T (CIRExitTimes.exitTime a c (S.toFinite T).process) ω =
      StoppingApproximation.cap T (CIRExitTimes.exitTime a c S.process) ω :=
  cap_exit_eq_of_prefix_eq (S.toFinite T).continuous S.continuous a c T ω
    (fun _ ht => S.toFinite_process_eq T ht ω)

/-- A pre-exit time on the retained horizon is also before the frozen path's exit. -/
theorem le_exit_toFinite {hBmeas : ∀ t, Measurable (B t)} {b σ : ℝ → ℝ} {x : ℝ}
    (S : GlobalSolution (μ := μ) hBmeas b σ x) (a c : ℝ) (T : ℝ≥0) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ T) (hτ : (t : WithTop ℝ≥0) ≤ CIRExitTimes.exitTime a c S.process ω) :
    (t : WithTop ℝ≥0) ≤ CIRExitTimes.exitTime a c (S.toFinite T).process ω := by
  have hcap : (t : WithTop ℝ≥0) ≤
      (StoppingApproximation.cap T (CIRExitTimes.exitTime a c S.process) ω : WithTop ℝ≥0) := by
    rw [StoppingApproximation.coe_cap]
    exact le_min hτ (WithTop.coe_le_coe.mpr ht)
  rw [← cap_exit_toFinite S a c T ω, StoppingApproximation.coe_cap] at hcap
  exact hcap.trans (min_le_left _ _)

private theorem withTop_le_of_nat_caps (a b : WithTop ℝ≥0)
    (h : ∀ n : ℕ, min a ((n : ℝ≥0) : WithTop ℝ≥0) ≤
      min b ((n : ℝ≥0) : WithTop ℝ≥0)) : a ≤ b := by
  by_contra hab
  have hba : b < a := lt_of_not_ge hab
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hba)
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hbn : b < ((n : ℝ≥0) : WithTop ℝ≥0) := by
    rw [← hs]
    exact WithTop.coe_lt_coe.mpr hn
  have hc := h n
  rw [min_eq_left hbn.le] at hc
  exact (not_lt_of_ge hc) (lt_min hba hbn)

/-- Integer caps determine a possibly infinite nonnegative time exactly. -/
theorem withTop_eq_of_nat_caps (a b : WithTop ℝ≥0)
    (h : ∀ n : ℕ, min a ((n : ℝ≥0) : WithTop ℝ≥0) =
      min b ((n : ℝ≥0) : WithTop ℝ≥0)) : a = b :=
  le_antisymm (withTop_le_of_nat_caps a b (fun n => (h n).le))
    (withTop_le_of_nat_caps b a (fun n => (h n).ge))

variable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

/-- The actual all-time solution at each canonical clipping level. -/
def solution (n : ℕ) : GlobalSolution (μ := μ) hBmeas
    (clippedDrift (lower x n) (upper x n))
    (clippedDiffusion F (lower x n) (upper x n)) x :=
  AllTimeClippedSolution.solution hB hBmeas hBcont
    (clippedDrift_lipschitz (lower x n) (upper x n))
    (clippedDiffusion_lipschitz (lt_trans zero_lt_one hF) (lower_pos x n)
      (CIRClippingFamily.interval_nonempty hx n).le) x

local notation "S" => solution hB hBmeas hBcont F x hF hx

def process (n : ℕ) : ℝ≥0 → Ω → ℝ := (S n).process

/-- The own exit of the all-time path, independent of any finite construction horizon. -/
def exit (n : ℕ) : Ω → WithTop ℝ≥0 :=
  CIRExitTimes.exitTime (lower x n) (upper x n) (S n).process

local notation "τ" => exit hB hBmeas hBcont F x hF hx

theorem initial_mem (n : ℕ) (ω : Ω) :
    (S n).process 0 ω ∈ Ioo (lower x n) (upper x n) := by
  rw [(S n).initial ω]
  exact initial_mem_interval hx n

theorem exit_isStoppingTime (n : ℕ) :
    IsStoppingTime (augFiltration (μ := μ) hBmeas) (τ n) :=
  CIRExitTimes.exitTime_isStoppingTime (lower x n) (upper x n)
    (S n).adapted (S n).continuous

/-- Inner exits agree after every finite cap, for the actual global paths. -/
theorem inner_capped_exit_eq (T : ℝ≥0) {n m : ℕ} (hnm : n ≤ m) :
    StoppingApproximation.cap T (τ n) =ᵐ[μ]
      StoppingApproximation.cap T
        (CIRExitTimes.exitTime (lower x n) (upper x n) (S m).process) := by
  have he := ClippedCompatibility.capped_exit_eq (lower x n) (upper x n)
    ((S n).toFinite T) ((S m).toFinite T) hB hBcont
    (lt_trans zero_lt_one hF) (lower_pos x n) le_rfl le_rfl
    (CIRClippingFamily.lower_antitone x hnm) (CIRClippingFamily.upper_monotone x hnm)
    ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩
  filter_upwards [he] with ω hω
  exact (cap_exit_toFinite (S n) (lower x n) (upper x n) T ω).symm.trans
    (hω.trans (cap_exit_toFinite (S m) (lower x n) (upper x n) T ω))

/-- The actual global paths agree through the common exit on each finite horizon. -/
theorem eq_until_commonExit_on_horizon (T : ℝ≥0) {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      (t : WithTop ℝ≥0) ≤ commonExit (lower x n) (upper x n) (S n).process (S m).process ω →
      (S n).process t ω = (S m).process t ω := by
  have he := ClippedCompatibility.eq_until_commonExit (lower x n) (upper x n)
    ((S n).toFinite T) ((S m).toFinite T) hB hBcont
    (lt_trans zero_lt_one hF) (lower_pos x n) le_rfl le_rfl
    (CIRClippingFamily.lower_antitone x hnm) (CIRClippingFamily.upper_monotone x hnm)
    ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩
  filter_upwards [he] with ω hω t ht hτ
  have hn : (t : WithTop ℝ≥0) ≤
      CIRExitTimes.exitTime (lower x n) (upper x n) (S n).process ω :=
    hτ.trans (min_le_left _ _)
  have hm : (t : WithTop ℝ≥0) ≤
      CIRExitTimes.exitTime (lower x n) (upper x n) (S m).process ω :=
    hτ.trans (min_le_right _ _)
  have hf := hω t ht (le_min
    (le_exit_toFinite (S n) (lower x n) (upper x n) T ω ht hn)
    (le_exit_toFinite (S m) (lower x n) (upper x n) T ω ht hm))
  simpa only [GlobalSolution.toFinite_process_eq _ _ ht] using hf

/-- Equality through the inner member's own exit, including the endpoint. -/
theorem eq_until_inner_exit_on_horizon (T : ℝ≥0) {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → (t : WithTop ℝ≥0) ≤ τ n ω →
      (S n).process t ω = (S m).process t ω := by
  filter_upwards [eq_until_commonExit_on_horizon hB hBmeas hBcont F x hF hx T hnm,
    inner_capped_exit_eq hB hBmeas hBcont F x hF hx T hnm] with ω he hc t ht htn
  have hcap : (t : WithTop ℝ≥0) ≤ (StoppingApproximation.cap T (τ n) ω : WithTop ℝ≥0) := by
    rw [StoppingApproximation.coe_cap]
    exact le_min htn (WithTop.coe_le_coe.mpr ht)
  rw [hc, StoppingApproximation.coe_cap] at hcap
  exact he t ht (le_min htn (hcap.trans (min_le_left _ _)))

/-- The finite-horizon restrictions are removed on one common event in time. -/
theorem eq_until_inner_exit {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ n ω →
      (S n).process t ω = (S m).process t ω := by
  have he : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ k → (t : WithTop ℝ≥0) ≤ τ n ω →
      (S n).process t ω = (S m).process t ω :=
    fun k => eq_until_inner_exit_on_horizon hB hBmeas hBcont F x hF hx k hnm
  filter_upwards [ae_all_iff.mpr he] with ω hω t ht
  exact hω (AllTimePathGluing.horizonIndex t) t (AllTimePathGluing.lt_horizonIndex t).le ht

/-- The actual possibly-infinite inner exit times agree, without capping. -/
theorem inner_exit_eq {n m : ℕ} (hnm : n ≤ m) :
    τ n =ᵐ[μ] CIRExitTimes.exitTime (lower x n) (upper x n) (S m).process := by
  have he : ∀ k : ℕ, StoppingApproximation.cap k (τ n) =ᵐ[μ]
      StoppingApproximation.cap k (CIRExitTimes.exitTime (lower x n) (upper x n) (S m).process) :=
    fun k => inner_capped_exit_eq hB hBmeas hBcont F x hF hx k hnm
  filter_upwards [ae_all_iff.mpr he] with ω hω
  apply withTop_eq_of_nat_caps
  intro k
  simpa only [StoppingApproximation.coe_cap] using congrArg (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) (hω k)

/-- Every pair of actual own exit times is ordered almost surely. -/
theorem exit_mono_pair {n m : ℕ} (hnm : n ≤ m) : ∀ᵐ ω ∂μ, τ n ω ≤ τ m ω := by
  filter_upwards [inner_exit_eq hB hBmeas hBcont F x hF hx hnm] with ω hω
  rw [hω]
  exact CIRExitTimes.exitTime_mono (X := (S m).process)
    (CIRClippingFamily.lower_antitone x hnm) (CIRClippingFamily.upper_monotone x hnm) ω

/-- One event orders the possibly infinite own exit times at all levels. -/
theorem exit_mono : ∀ᵐ ω ∂μ, Monotone fun n => τ n ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases hnm : n ≤ m
  · filter_upwards [exit_mono_pair hB hBmeas hBcont F x hF hx hnm] with ω hω using fun _ => hω
  · exact ae_of_all μ fun _ h => (hnm h).elim

/-- One event works simultaneously for every clipping level and every time. -/
theorem compatible_ae : ∀ᵐ ω ∂μ, ∀ n m : ℕ, n ≤ m → ∀ t : ℝ≥0,
    (t : WithTop ℝ≥0) ≤ τ n ω → (S n).process t ω = (S m).process t ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases hnm : n ≤ m
  · filter_upwards [eq_until_inner_exit hB hBmeas hBcont F x hF hx hnm] with ω hω using fun _ => hω
  · exact ae_of_all μ fun _ h => (hnm h).elim

end ItoPort.CIRGlobalClippingFamily
