import ItoPort.ClippedCoefficientComparison

/-!
# Exit-time agreement on a fixed finite horizon

For two continuous paths, equality of the processes stopped at their first
common exit on `[0,T]` forces equality of their exit times capped at `T`.
If one path exited strictly earlier before the horizon, it would lie in the
closed exit target at that instant while the other remained in the open
interval, contradicting the assumed stopped-state equality.

No initial-state or positivity hypothesis is needed. The conclusion is about
finite capped exits; equality beyond the supplied horizon is not asserted.
-/

noncomputable section

namespace ItoPort.ExitTimeAgreement

open MeasureTheory Filter Set
open CIRExitTimes ClippedCoefficientComparison
open scoped NNReal

variable {Ω : Type*} {X Y : ℝ≥0 → Ω → ℝ} {a b : ℝ}

private theorem commonExit_swap (a b : ℝ) (X Y : ℝ≥0 → Ω → ℝ) :
    commonExit a b Y X = commonExit a b X Y :=
  funext fun _ => min_comm _ _

/-- A finite exit cannot precede the other exit while the common-stopped paths agree.
The horizon endpoint is included. -/
theorem not_exit_lt_of_stopped_eq
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (T : ℝ≥0) (ω : Ω)
    (hEq : ∀ t ≤ T,
      stoppedProcess X (commonExit a b X Y) t ω =
        stoppedProcess Y (commonExit a b X Y) t ω)
    (hXT : exitTime a b X ω ≤ (T : WithTop ℝ≥0)) :
    ¬ exitTime a b X ω < exitTime a b Y ω := by
  intro hXY
  have hfinite : exitTime a b X ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hXT
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hsT : s ≤ T := by
    apply WithTop.coe_le_coe.mp
    rw [hs]
    exact hXT
  have hsρ : (s : WithTop ℝ≥0) ≤ commonExit a b X Y ω := by
    change (s : WithTop ℝ≥0) ≤ min (exitTime a b X ω) (exitTime a b Y ω)
    rw [hs]
    exact le_min le_rfl hXY.le
  have hsame := hEq s hsT
  rw [stoppedProcess_eq_before hsρ, stoppedProcess_eq_before hsρ] at hsame
  have hout : X s ω ∈ boundaryTarget a b := finite_exit_mem hXcont hs.symm
  have hin : Y s ω ∈ Ioo a b := inside_before_exit (by rw [hs]; exact hXY)
  exact (not_mem_boundaryTarget.mpr hin) (hsame ▸ hout)

private theorem min_exitTime_le_of_stopped_eq
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    (T : ℝ≥0) (ω : Ω)
    (hEq : ∀ t ≤ T,
      stoppedProcess X (commonExit a b X Y) t ω =
        stoppedProcess Y (commonExit a b X Y) t ω) :
    min (exitTime a b X ω) (T : WithTop ℝ≥0) ≤
      min (exitTime a b Y ω) (T : WithTop ℝ≥0) := by
  apply le_of_not_gt
  intro hmin
  have hYT : exitTime a b Y ω ≤ (T : WithTop ℝ≥0) := by
    by_contra hnot
    have hcap : min (exitTime a b Y ω) (T : WithTop ℝ≥0) = T :=
      min_eq_right (le_of_not_ge hnot)
    rw [hcap] at hmin
    exact (not_lt_of_ge (min_le_right _ _)) hmin
  have hYX : exitTime a b Y ω < exitTime a b X ω := by
    rw [min_eq_left hYT] at hmin
    exact hmin.trans_le (min_le_left _ _)
  have hswap : ∀ t ≤ T,
      stoppedProcess Y (commonExit a b Y X) t ω =
        stoppedProcess X (commonExit a b Y X) t ω := by
    intro t ht
    rw [commonExit_swap]
    exact (hEq t ht).symm
  exact not_exit_lt_of_stopped_eq hYcont T ω hswap hYT hYX

/-- Equality through the fixed horizon yields equality of the extended exit-time caps. -/
theorem min_exitTime_eq_of_stopped_eq
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    (T : ℝ≥0) (ω : Ω)
    (hEq : ∀ t ≤ T,
      stoppedProcess X (commonExit a b X Y) t ω =
        stoppedProcess Y (commonExit a b X Y) t ω) :
    min (exitTime a b X ω) (T : WithTop ℝ≥0) =
      min (exitTime a b Y ω) (T : WithTop ℝ≥0) := by
  apply le_antisymm (min_exitTime_le_of_stopped_eq hYcont T ω hEq)
  apply min_exitTime_le_of_stopped_eq hXcont T ω
  intro t ht
  rw [commonExit_swap]
  exact (hEq t ht).symm

/-- Nonnegative-real cap form, including `T = 0`. -/
theorem cap_exitTime_eq_of_stopped_eq
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    (T : ℝ≥0) (ω : Ω)
    (hEq : ∀ t ≤ T,
      stoppedProcess X (commonExit a b X Y) t ω =
        stoppedProcess Y (commonExit a b X Y) t ω) :
    StoppingApproximation.cap T (exitTime a b X) ω =
      StoppingApproximation.cap T (exitTime a b Y) ω := by
  apply WithTop.coe_injective
  simp only [StoppingApproximation.coe_cap]
  exact min_exitTime_eq_of_stopped_eq hXcont hYcont T ω hEq

/-- A common almost-everywhere stopped-path identity gives an almost-everywhere cap identity. -/
theorem cap_exitTime_ae_eq_of_stopped_eq
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hYcont : ∀ ω, Continuous (fun t => Y t ω))
    (T : ℝ≥0)
    (hEq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      stoppedProcess X (commonExit a b X Y) t ω =
        stoppedProcess Y (commonExit a b X Y) t ω) :
    StoppingApproximation.cap T (exitTime a b X) =ᵐ[μ]
      StoppingApproximation.cap T (exitTime a b Y) := by
  filter_upwards [hEq] with ω hω
  exact cap_exitTime_eq_of_stopped_eq hXcont hYcont T ω hω

end ItoPort.ExitTimeAgreement
