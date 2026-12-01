import ItoPort.CIRBranchedCycleTimes

/-! # Exact shifts of endpoint-branched cycles

A finite starting time is translated out of the literal exit, selected waypoint,
and return recursion. Intermediate or final infinite hitting times are preserved;
no recurrence or stochastic independence is assumed in these path identities.
-/

noncomputable section
namespace ItoPort.CIRBranchedCycleShift
open MeasureTheory Set
open CIRBranchedCycleTimes ThresholdCycleShift
open scoped NNReal Classical

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}

/-- Closed-target hits commute with a translation of both path and start. -/
theorem hitAfter_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    {C : Set ℝ} (hC : IsClosed C) {U V : Ω → WithTop ℝ≥0} {ω : Ω}
    (hUV : U ω = (s ω : WithTop ℝ≥0) + V ω) :
    ThresholdHittingPolicy.hitAfterStopping X C U ω =
      (s ω : WithTop ℝ≥0) + ThresholdHittingPolicy.hitAfterStopping (shift X s) C V ω := by
  cases hv : V ω with
  | top =>
    have hu : U ω = ⊤ := by rw [hUV, hv, add_top]
    rw [ThresholdHittingPolicy.hitAfterStopping_of_top C hu,
      ThresholdHittingPolicy.hitAfterStopping_of_top C hv, add_top]
  | coe v =>
    have hu : U ω = ((s ω + v : ℝ≥0) : WithTop ℝ≥0) := by rw [hUV, hv, WithTop.coe_add]
    rw [ThresholdHittingPolicy.hitAfterStopping_of_coe C hu,
      ThresholdHittingPolicy.hitAfterStopping_of_coe C hv]
    exact hittingAfter_shift hX s hC v ω

theorem exitFrom_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (gamma beta : ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hτ : τ ω = (s ω : WithTop ℝ≥0)) :
    exitFrom X gamma beta τ ω = (s ω : WithTop ℝ≥0) + exitTime (shift X s) gamma beta ω := by
  exact hitAfter_shift hX s (C := {gamma,beta})
    (isClosed_singleton.union isClosed_singleton) (U := τ)
    (V := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) (ω := ω)
    (by rw [hτ]; exact (add_zero _).symm)

theorem stoppedValue_shift (s : Ω → ℝ≥0) {U V : Ω → WithTop ℝ≥0} {ω : Ω}
    (hUV : U ω = (s ω : WithTop ℝ≥0) + V ω) (hV : V ω ≠ ⊤) :
    stoppedValue X U ω = stoppedValue (shift X s) V ω := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hV
  have hu : U ω = ((s ω + v : ℝ≥0) : WithTop ℝ≥0) := by rw [hUV, ← hv, WithTop.coe_add]
  simp only [stoppedValue, hu, ← hv, WithTop.untopA, WithTop.untopD_coe, shift]

theorem waypointFrom_of_exit_top (gamma beta dLower dUpper : ℝ)
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : exitFrom X gamma beta τ ω = ⊤) :
    waypointFrom X gamma beta dLower dUpper τ ω = ⊤ := by
  by_cases ha : ω ∈ lowerEventFrom X gamma beta τ
  · rw [waypointFrom, piecewise_eq_of_mem _ _ _ ha]
    exact ThresholdHittingPolicy.hitAfterStopping_of_top _ h
  · rw [waypointFrom, piecewise_eq_of_notMem _ _ _ ha]
    exact ThresholdHittingPolicy.hitAfterStopping_of_top _ h

theorem waypointFrom_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (gamma beta dLower dUpper : ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hτ : τ ω = (s ω : WithTop ℝ≥0)) :
    waypointFrom X gamma beta dLower dUpper τ ω =
      (s ω : WithTop ℝ≥0) + waypointTime (shift X s) gamma beta dLower dUpper ω := by
  have he := exitFrom_shift hX s gamma beta hτ
  by_cases hf : exitTime (shift X s) gamma beta ω = ⊤
  · have ho : exitFrom X gamma beta τ ω = ⊤ := by rw [he, hf, add_top]
    have h1 := waypointFrom_of_exit_top gamma beta dLower dUpper ho
    have h2 := waypointFrom_of_exit_top gamma beta dLower dUpper hf
    rw [h1]
    change ⊤ = (s ω : WithTop ℝ≥0) + waypointFrom (shift X s) gamma beta dLower dUpper (fun _ => (0 : ℝ≥0)) ω
    rw [h2, add_top]
  · have hv := stoppedValue_shift (X := X) s he hf
    have ha : ω ∈ lowerEventFrom X gamma beta τ ↔ ω ∈ lowerEvent (shift X s) gamma beta := by
      change stoppedValue X (exitFrom X gamma beta τ) ω = gamma ↔
        stoppedValue (shift X s) (exitTime (shift X s) gamma beta) ω = gamma
      rw [hv]
    by_cases h : ω ∈ lowerEventFrom X gamma beta τ
    · rw [waypointFrom, piecewise_eq_of_mem _ _ _ h,
        waypoint_of_lower (shift X s) gamma beta dLower dUpper (ha.mp h)]
      exact hitAfter_shift hX s isClosed_singleton he
    · rw [waypointFrom, piecewise_eq_of_notMem _ _ _ h,
        waypoint_of_not_lower (shift X s) gamma beta dLower dUpper (fun hc => h (ha.mpr hc))]
      exact hitAfter_shift hX s isClosed_singleton he

/-- Every complete branch cycle translates exactly, including non-returning paths. -/
theorem returnFrom_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (gamma z beta dLower dUpper : ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hτ : τ ω = (s ω : WithTop ℝ≥0)) :
    returnFrom X gamma z beta dLower dUpper τ ω =
      (s ω : WithTop ℝ≥0) + returnTime (shift X s) gamma z beta dLower dUpper ω :=
  hitAfter_shift hX s isClosed_singleton (waypointFrom_shift hX s gamma beta dLower dUpper hτ)

/-- On finite complete cycles, the translated duration is the actual time difference. -/
theorem return_duration_shift (hX : ∀ ω, Continuous (fun t => X t ω)) (s : Ω → ℝ≥0)
    (gamma z beta dLower dUpper : ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hτ : τ ω = (s ω : WithTop ℝ≥0))
    (hR : returnFrom X gamma z beta dLower dUpper τ ω ≠ ⊤) :
    StoppingTimeFiniteMean.realTime (returnFrom X gamma z beta dLower dUpper τ) ω - s ω =
      StoppingTimeFiniteMean.realTime (returnTime (shift X s) gamma z beta dLower dUpper) ω := by
  have he := returnFrom_shift hX s gamma z beta dLower dUpper hτ
  have hf : returnTime (shift X s) gamma z beta dLower dUpper ω ≠ ⊤ := by
    intro hf
    exact hR (by rw [he, hf, add_top])
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hf
  have hs : returnFrom X gamma z beta dLower dUpper τ ω = ((s ω + r : ℝ≥0) : WithTop ℝ≥0) := by
    rw [he, ← hr, WithTop.coe_add]
  unfold StoppingTimeFiniteMean.realTime
  rw [hs, ← hr, WithTop.untopD_coe, WithTop.untopD_coe, NNReal.coe_add]
  ring

end ItoPort.CIRBranchedCycleShift
