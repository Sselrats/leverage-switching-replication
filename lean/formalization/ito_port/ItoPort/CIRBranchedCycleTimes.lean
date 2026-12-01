import ItoPort.CIRExitTrialMoments

/-! # Actual endpoint-branched CIR return cycles

Start at z, hit {gamma,beta}, then hit the endpoint-dependent positive waypoint,
and return to z. The branch is chosen in the stopped sigma algebra. No ordering
between gamma and the lower waypoint, or beta and the upper waypoint, is used.
-/

noncomputable section
namespace ItoPort.CIRBranchedCycleTimes
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open scoped NNReal Topology Classical

variable {Ω : Type*}

def exitFrom (X : ℝ≥0 → Ω → ℝ) (gamma beta : ℝ) (τ : Ω → WithTop ℝ≥0) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {gamma,beta} τ

def lowerEventFrom (X : ℝ≥0 → Ω → ℝ) (gamma beta : ℝ) (τ : Ω → WithTop ℝ≥0) : Set Ω :=
  {ω | stoppedValue X (exitFrom X gamma beta τ) ω = gamma}

def waypointFrom (X : ℝ≥0 → Ω → ℝ) (gamma beta dLower dUpper : ℝ)
    (τ : Ω → WithTop ℝ≥0) : Ω → WithTop ℝ≥0 :=
  (lowerEventFrom X gamma beta τ).piecewise
    (ThresholdHittingPolicy.hitAfterStopping X {dLower} (exitFrom X gamma beta τ))
    (ThresholdHittingPolicy.hitAfterStopping X {dUpper} (exitFrom X gamma beta τ))

def returnFrom (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ)
    (τ : Ω → WithTop ℝ≥0) : Ω → WithTop ℝ≥0 :=
  ThresholdHittingPolicy.hitAfterStopping X {z} (waypointFrom X gamma beta dLower dUpper τ)

def exitTime (X : ℝ≥0 → Ω → ℝ) (gamma beta : ℝ) : Ω → WithTop ℝ≥0 :=
  exitFrom X gamma beta (fun _ => (0 : ℝ≥0))

def lowerEvent (X : ℝ≥0 → Ω → ℝ) (gamma beta : ℝ) : Set Ω :=
  lowerEventFrom X gamma beta (fun _ => (0 : ℝ≥0))

def waypointTime (X : ℝ≥0 → Ω → ℝ) (gamma beta dLower dUpper : ℝ) : Ω → WithTop ℝ≥0 :=
  waypointFrom X gamma beta dLower dUpper (fun _ => (0 : ℝ≥0))

def returnTime (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ) : Ω → WithTop ℝ≥0 :=
  returnFrom X gamma z beta dLower dUpper (fun _ => (0 : ℝ≥0))

theorem waypoint_of_lower (X : ℝ≥0 → Ω → ℝ) (gamma beta dLower dUpper : ℝ) {ω : Ω}
    (h : ω ∈ lowerEvent X gamma beta) :
    waypointTime X gamma beta dLower dUpper ω =
      ThresholdHittingPolicy.hitAfterStopping X {dLower} (exitTime X gamma beta) ω :=
  piecewise_eq_of_mem _ _ _ h

theorem waypoint_of_not_lower (X : ℝ≥0 → Ω → ℝ) (gamma beta dLower dUpper : ℝ) {ω : Ω}
    (h : ω ∉ lowerEvent X gamma beta) :
    waypointTime X gamma beta dLower dUpper ω =
      ThresholdHittingPolicy.hitAfterStopping X {dUpper} (exitTime X gamma beta) ω :=
  piecewise_eq_of_notMem _ _ _ h

theorem exit_le_waypoint (X : ℝ≥0 → Ω → ℝ) (gamma beta dLower dUpper : ℝ) (ω : Ω) :
    exitTime X gamma beta ω ≤ waypointTime X gamma beta dLower dUpper ω := by
  by_cases h : ω ∈ lowerEvent X gamma beta
  · rw [waypoint_of_lower X gamma beta dLower dUpper h]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _
  · rw [waypoint_of_not_lower X gamma beta dLower dUpper h]
    exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _

theorem waypoint_le_return (X : ℝ≥0 → Ω → ℝ) (gamma z beta dLower dUpper : ℝ) (ω : Ω) :
    waypointTime X gamma beta dLower dUpper ω ≤ returnTime X gamma z beta dLower dUpper ω :=
  ThresholdHittingPolicy.start_le_hitAfterStopping _ _ _

section Stopping
variable {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))

include hX hcont in
theorem exit_stopping (gamma beta : ℝ) : IsStoppingTime 𝓕 (exitTime X gamma beta) :=
  ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    (isClosed_singleton.union isClosed_singleton) hX hcont (isStoppingTime_const 𝓕 (0 : ℝ≥0))

include hX hcont in
theorem lowerEvent_measurable (gamma beta : ℝ) :
    MeasurableSet[(exit_stopping hX hcont gamma beta).measurableSpace] (lowerEvent X gamma beta) :=
  (measurable_stoppedValue (hX.isStronglyProgressive_of_continuous hcont)
    (exit_stopping hX hcont gamma beta)) (measurableSet_singleton gamma)

/-- Pasting later stopping times on an event known at the earlier stop. -/
theorem stopping_piecewise {τ L U : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hL : IsStoppingTime 𝓕 L) (hU : IsStoppingTime 𝓕 U)
    (hτL : τ ≤ L) (hτU : τ ≤ U) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) : IsStoppingTime 𝓕 (A.piecewise L U) := by
  have hAL := hτ.measurableSpace_mono hL hτL _ hA
  have hAU := hτ.measurableSpace_mono hU hτU _ hA.compl
  intro t
  have he : {ω | A.piecewise L U ω ≤ (t : WithTop ℝ≥0)} =
      (A ∩ {ω | L ω ≤ t}) ∪ (Aᶜ ∩ {ω | U ω ≤ t}) := by
    ext ω
    by_cases h : ω ∈ A <;> simp [h]
  rw [he]
  exact (hAL.2 t).union (hAU.2 t)

include hX hcont in
theorem waypoint_stopping (gamma beta dLower dUpper : ℝ) :
    IsStoppingTime 𝓕 (waypointTime X gamma beta dLower dUpper) := by
  apply stopping_piecewise (exit_stopping hX hcont gamma beta)
    (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (A := {dLower}) isClosed_singleton hX hcont
      (exit_stopping hX hcont gamma beta))
    (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (A := {dUpper}) isClosed_singleton hX hcont
      (exit_stopping hX hcont gamma beta))
  · exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _
  · exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _
  · exact lowerEvent_measurable hX hcont gamma beta

include hX hcont in
theorem return_stopping (gamma z beta dLower dUpper : ℝ) :
    IsStoppingTime 𝓕 (returnTime X gamma z beta dLower dUpper) :=
  ThresholdHittingPolicy.hitAfterStopping_isStoppingTime isClosed_singleton hX hcont
    (waypoint_stopping hX hcont gamma beta dLower dUpper)

include hX hcont in
theorem exitFrom_stopping (gamma beta : ℝ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 (exitFrom X gamma beta τ) :=
  ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    (isClosed_singleton.union isClosed_singleton) hX hcont hτ

include hX hcont in
theorem lowerEventFrom_measurable (gamma beta : ℝ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[(exitFrom_stopping hX hcont gamma beta hτ).measurableSpace]
      (lowerEventFrom X gamma beta τ) :=
  (measurable_stoppedValue (hX.isStronglyProgressive_of_continuous hcont)
    (exitFrom_stopping hX hcont gamma beta hτ)) (measurableSet_singleton gamma)

include hX hcont in
theorem waypointFrom_stopping (gamma beta dLower dUpper : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 (waypointFrom X gamma beta dLower dUpper τ) := by
  apply stopping_piecewise (exitFrom_stopping hX hcont gamma beta hτ)
    (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (A := {dLower}) isClosed_singleton hX hcont
      (exitFrom_stopping hX hcont gamma beta hτ))
    (ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (A := {dUpper}) isClosed_singleton hX hcont
      (exitFrom_stopping hX hcont gamma beta hτ))
  · exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _
  · exact ThresholdHittingPolicy.start_le_hitAfterStopping _ _
  · exact lowerEventFrom_measurable hX hcont gamma beta hτ

include hX hcont in
theorem returnFrom_stopping (gamma z beta dLower dUpper : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓕 (returnFrom X gamma z beta dLower dUpper τ) :=
  ThresholdHittingPolicy.hitAfterStopping_isStoppingTime isClosed_singleton hX hcont
    (waypointFrom_stopping hX hcont gamma beta dLower dUpper hτ)

end Stopping

/-- On finite paths, the strictly stopped endpoint and its finite representative agree. -/
theorem stoppedValue_eq_finiteTime {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {ω : Ω} (h : τ ω ≠ ⊤) :
    stoppedValue X τ ω = X (BrownianStoppingRestartAE.finiteTime τ ω) ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
  simp only [stoppedValue, BrownianStoppingRestartAE.finiteTime, ← ht,
    WithTop.untopA, WithTop.untopD_coe]

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F gamma z beta : ℝ) (hF : 1 < F) (hg : 0 < gamma)
    (hgz : gamma < z) (hzb : z < beta)

local notation "hz" => lt_trans hg hgz
local notation "hb" => lt_trans (lt_trans hg hgz) hzb
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz
local notation "τ" => exitTime (CIRConstructedProcess.Solution.process S) gamma beta
local notation "A" => lowerEvent (CIRConstructedProcess.Solution.process S) gamma beta
include hzb

theorem exit_finite_state : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ ∧
    ((S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = gamma ∨
     (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = beta) :=
  CIRExitTrialCycles.exits_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb 0

theorem exit_eq_twoSided : τ = CIRTwoSidedExit.time hBF hcont hnull F z hF hz gamma beta :=
  CIRExitTrialMoments.first_exit_eq hBF hcont hnull F gamma z beta hF hg hgz hzb

theorem lower_probability : μ.real A =
    (Switching.ContactArea.E F beta - Switching.ContactArea.E F z) /
      (Switching.ContactArea.E F beta - Switching.ContactArea.E F gamma) := by
  have he : A =ᵐ[μ] {ω | CIRTwoSidedExit.terminal hBF hcont hnull F z hF hz gamma beta ω = gamma} := by
    filter_upwards [exit_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb] with ω hω
    apply propext
    change stoppedValue (S).process τ ω = gamma ↔ _
    rw [stoppedValue_eq_finiteTime hω.1,
      exit_eq_twoSided hBF hcont hnull F gamma z beta hF hg hgz hzb]
    rfl
  exact (congrArg ENNReal.toReal (measure_congr he)).trans
    (CIRExitTrialMoments.lower_probability hBF hcont hnull F gamma z beta hF hg hgz hzb)

theorem upper_probability : μ.real Aᶜ =
    (Switching.ContactArea.E F z - Switching.ContactArea.E F gamma) /
      (Switching.ContactArea.E F beta - Switching.ContactArea.E F gamma) := by
  have hA : MeasurableSet A := (exit_stopping hS (S).continuous gamma beta).measurableSpace_le _
    (lowerEvent_measurable hS (S).continuous gamma beta)
  rw [probReal_compl_eq_one_sub hA, lower_probability hBF hcont hnull F gamma z beta hF hg hgz hzb]
  have hd := CanonicalEntryClock.scale_difference_pos hF hg (hgz.trans hzb)
  field_simp [hd.ne']
  ring

theorem exit_state_on_branches : ∀ᵐ ω ∂μ,
    (ω ∈ A → (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = gamma) ∧
    (ω ∉ A → (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = beta) := by
  filter_upwards [exit_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb] with ω hω
  have he := stoppedValue_eq_finiteTime (X := (S).process) hω.1
  refine ⟨fun h => he.symm.trans h, fun h => ?_⟩
  rcases hω.2 with hl | hu
  · exact (h (he.trans hl)).elim
  · exact hu

theorem waypoint_finite_state (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper) :
    ∀ᵐ ω ∂μ, waypointTime (S).process gamma beta dLower dUpper ω ≠ ⊤ ∧
      (ω ∈ A → (S).process (BrownianStoppingRestartAE.finiteTime
        (waypointTime (S).process gamma beta dLower dUpper) ω) ω = dLower) ∧
      (ω ∉ A → (S).process (BrownianStoppingRestartAE.finiteTime
        (waypointTime (S).process gamma beta dLower dUpper) ω) ω = dUpper) := by
  have ht := exit_stopping hS (S).continuous gamma beta
  have hf := (exit_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb).mono fun _ h => h.1
  have hL := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz ht hf hg dLower hdL
  have hU := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz ht hf hb dUpper hdU
  filter_upwards [exit_state_on_branches hBF hcont hnull F gamma z beta hF hg hgz hzb, hL, hU]
    with ω hω hL hU
  have hf' : waypointTime (S).process gamma beta dLower dUpper ω ≠ ⊤ := by
    by_cases ha : ω ∈ A
    · rw [waypoint_of_lower _ _ _ _ _ ha]
      exact hL (hω.1 ha)
    · rw [waypoint_of_not_lower _ _ _ _ _ ha]
      exact hU (hω.2 ha)
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hf'
  have he : BrownianStoppingRestartAE.finiteTime
      (waypointTime (S).process gamma beta dLower dUpper) ω = t := by
    simp only [BrownianStoppingRestartAE.finiteTime, ← ht, WithTop.untopD_coe]
  refine ⟨hf', ?_, ?_⟩
  · intro ha
    rw [he]
    apply ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous
    exact (waypoint_of_lower _ _ _ _ _ ha).symm.trans ht.symm
  · intro ha
    rw [he]
    apply ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous
    exact (waypoint_of_not_lower _ _ _ _ _ ha).symm.trans ht.symm

theorem return_finite_state (dLower dUpper : ℝ) (hdL : 0 < dLower) (hdU : 0 < dUpper) :
    ∀ᵐ ω ∂μ, returnTime (S).process gamma z beta dLower dUpper ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (returnTime (S).process gamma z beta dLower dUpper) ω) ω = z := by
  have hs := waypoint_stopping hS (S).continuous gamma beta dLower dUpper
  have hm := waypoint_finite_state hBF hcont hnull F gamma z beta hF hg hgz hzb dLower dUpper hdL hdU
  have hf := hm.mono fun _ h => h.1
  have hL := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz hs hf hdL z hz
  have hU := CIRExitTrialCycles.hitAfter_finite_on_hit hBF hcont hnull F z hF hz hs hf hdU z hz
  have hr : ∀ᵐ ω ∂μ, returnTime (S).process gamma z beta dLower dUpper ω ≠ ⊤ := by
    filter_upwards [hm, hL, hU] with ω hω hL hU
    by_cases ha : ω ∈ A
    · exact hL (hω.2.1 ha)
    · exact hU (hω.2.2 ha)
  filter_upwards [hr, BrownianStoppingRestartAE.coe_finiteTime_ae hr] with ω hf he
  exact ⟨hf, ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous he.symm⟩

end Actual
end ItoPort.CIRBranchedCycleTimes
