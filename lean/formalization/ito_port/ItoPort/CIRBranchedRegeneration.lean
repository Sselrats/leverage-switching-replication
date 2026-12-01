import ItoPort.CIRBranchedCycleShift

/-! # Actual repeated endpoint-branched return times

Every cycle is the literal From recursion on the same supplied CIR path.
Stopping, monotonicity, finite completion and the common restart state are
proved before any independent-mark or renewal theorem is applied.
-/

noncomputable section
namespace ItoPort.CIRBranchedRegeneration
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes
open scoped NNReal Classical

variable {Ω : Type*}

def times (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ => (0 : ℝ≥0)
  | n + 1 => returnFrom X gamma z beta dLower dUpper (times X gamma z beta dLower dUpper n)

@[simp] theorem times_zero (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ) :
    times X gamma z beta dLower dUpper 0 = fun _ => ((0 : ℝ≥0) : WithTop ℝ≥0) := rfl

@[simp] theorem times_succ (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ) (n : ℕ) :
    times X gamma z beta dLower dUpper (n+1) =
      returnFrom X gamma z beta dLower dUpper (times X gamma z beta dLower dUpper n) := rfl

theorem start_le_returnFrom (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : τ ω ≤ returnFrom X gamma z beta dLower dUpper τ ω := by
  have h0 : τ ω ≤ exitFrom X gamma beta τ ω :=
    ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
  have h1 : exitFrom X gamma beta τ ω ≤ waypointFrom X gamma beta dLower dUpper τ ω := by
    by_cases ha : ω ∈ lowerEventFrom X gamma beta τ
    · rw [waypointFrom, piecewise_eq_of_mem _ _ _ ha]
      exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
    · rw [waypointFrom, piecewise_eq_of_notMem _ _ _ ha]
      exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
  exact h0.trans (h1.trans (ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _))

theorem times_mono (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ) (ω : Ω) :
    Monotone (fun n => times X gamma z beta dLower dUpper n ω) :=
  monotone_nat_of_le_succ fun n => start_le_returnFrom X gamma z beta dLower dUpper
    (times X gamma z beta dLower dUpper n) ω

section Stopping
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))

include hX hcont in
theorem times_stopping (gamma z beta dLower dUpper : ℝ) (n : ℕ) :
    IsStoppingTime 𝓕 (times X gamma z beta dLower dUpper n) := by
  induction n with
  | zero => exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | succ n ih => exact returnFrom_stopping hX hcont gamma z beta dLower dUpper ih

end Stopping

/-- Target inclusion decreases the extended hit, including infinite starts. -/
theorem hitAfter_target_anti (X : ℝ≥0 → Ω → ℝ) {C D : Set ℝ} (hCD : C ⊆ D)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    ThresholdHittingPolicy.hitAfterStopping X D τ ω ≤
      ThresholdHittingPolicy.hitAfterStopping X C τ ω := by
  cases ht : τ ω with
  | top => simp only [ThresholdHittingPolicy.hitAfterStopping, ht, ite_true, le_refl]
  | coe t =>
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe D ht,
      ThresholdHittingPolicy.hitAfterStopping_of_coe C ht]
    exact hittingAfter_apply_anti X t ω hCD

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F gamma z beta dLower dUpper : ℝ) (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < z) (hzb : z < beta) (hdL : 0 < dLower) (hdU : 0 < dUpper)

local notation "hz" => lt_trans hg hgz
local notation "hb" => lt_trans (lt_trans hg hgz) hzb
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz
include hzb hdL hdU

/-- A genuine fixed-z return may be restarted in the original supplied filtration. -/
theorem from_finite_state {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hstate : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = z) :
    ∀ᵐ ω ∂μ, returnFrom (S).process gamma z beta dLower dUpper τ ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (returnFrom (S).process gamma z beta dLower dUpper τ) ω) ω = z := by
  let ε := exitFrom (S).process gamma beta τ
  let σ := waypointFrom (S).process gamma beta dLower dUpper τ
  let A := lowerEventFrom (S).process gamma beta τ
  have he := exitFrom_stopping hS (S).continuous gamma beta hτ
  have hs := waypointFrom_stopping hS (S).continuous gamma beta dLower dUpper hτ
  have hupper := CIRRegenerativeTimes.hitAfter_finite hBF hcont hnull F z hF hz
    hτ hfinite hz hstate beta hb
  have hε : ∀ᵐ ω ∂μ, ε ω ≠ ⊤ := by
    filter_upwards [hupper] with ω hw
    apply ne_top_of_le_ne_top hw
    exact hitAfter_target_anti (S).process
      (by intro y hy; simp only [mem_singleton_iff] at hy; simp [hy]) τ ω
  have hboundary : ∀ᵐ ω ∂μ,
      (S).process (BrownianStoppingRestartAE.finiteTime ε ω) ω = gamma ∨
      (S).process (BrownianStoppingRestartAE.finiteTime ε ω) ω = beta := by
    filter_upwards [BrownianStoppingRestartAE.coe_finiteTime_ae hε] with ω hw
    simpa only [mem_union, mem_insert_iff, mem_singleton_iff] using
      ThresholdHittingPolicy.finite_hitAfterStopping_mem
        (isClosed_singleton.union isClosed_singleton) (S).continuous hw.symm
  have hL := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz he hε hg dLower hdL
  have hU := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz he hε hb dUpper hdU
  have hσ : ∀ᵐ ω ∂μ, σ ω ≠ ⊤ ∧
      ((S).process (BrownianStoppingRestartAE.finiteTime σ ω) ω = dLower ∨
       (S).process (BrownianStoppingRestartAE.finiteTime σ ω) ω = dUpper) := by
    filter_upwards [hε, hboundary, hL, hU] with ω hf hbd hL hU
    have hv := stoppedValue_eq_finiteTime (X := (S).process) hf
    have hfσ : σ ω ≠ ⊤ := by
      by_cases ha : ω ∈ A
      · change A.piecewise _ _ ω ≠ ⊤
        rw [piecewise_eq_of_mem _ _ _ ha]
        exact hL (hv.symm.trans ha)
      · have hβ : (S).process (BrownianStoppingRestartAE.finiteTime ε ω) ω = beta :=
          hbd.resolve_left (fun hγ => ha (hv.trans hγ))
        change A.piecewise _ _ ω ≠ ⊤
        rw [piecewise_eq_of_notMem _ _ _ ha]
        exact hU hβ
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfσ
    have ht' : BrownianStoppingRestartAE.finiteTime σ ω = t := by
      simp only [BrownianStoppingRestartAE.finiteTime, ← ht, WithTop.untopD_coe]
    refine ⟨hfσ, ?_⟩
    rw [ht']
    by_cases ha : ω ∈ A
    · left
      apply ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous
      exact (piecewise_eq_of_mem _ _ _ ha).symm.trans ht.symm
    · right
      apply ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous
      exact (piecewise_eq_of_notMem _ _ _ ha).symm.trans ht.symm
  have hρL := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz hs
    (hσ.mono fun _ h => h.1) hdL z hz
  have hρU := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz hs
    (hσ.mono fun _ h => h.1) hdU z hz
  have hρ : ∀ᵐ ω ∂μ, returnFrom (S).process gamma z beta dLower dUpper τ ω ≠ ⊤ := by
    filter_upwards [hσ, hρL, hρU] with ω hw hL hU
    exact hw.2.elim hL hU
  filter_upwards [hρ, BrownianStoppingRestartAE.coe_finiteTime_ae hρ] with ω hf heq
  exact ⟨hf, ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous heq.symm⟩

theorem times_finite_state (n : ℕ) :
    ∀ᵐ ω ∂μ, times (S).process gamma z beta dLower dUpper n ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (times (S).process gamma z beta dLower dUpper n) ω) ω = z := by
  induction n with
  | zero => exact ae_of_all μ fun ω => ⟨WithTop.coe_ne_top, (S).initial ω⟩
  | succ n ih =>
    exact from_finite_state hBF hcont hnull F gamma z beta dLower dUpper hF hg hgz hzb hdL hdU
      (times_stopping hS (S).continuous gamma z beta dLower dUpper n)
      (ih.mono fun _ h => h.1) (ih.mono fun _ h => h.2)

theorem all_finite_states : ∀ᵐ ω ∂μ, ∀ n,
    times (S).process gamma z beta dLower dUpper n ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (times (S).process gamma z beta dLower dUpper n) ω) ω = z :=
  ae_all_iff.mpr (times_finite_state hBF hcont hnull F gamma z beta dLower dUpper hF hg hgz hzb hdL hdU)

end Actual
end ItoPort.CIRBranchedRegeneration
