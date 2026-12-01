import ItoPort.CIRStoppedMean
import ItoPort.CIRLocalCoefficients
import ItoPort.StoppingApproximation

/-!
# Removing coefficient clipping before the actual exit time

For a continuous path starting in a compact positive interval, the stopped
clipped drift is exactly the CIR drift used in the stopped-moment theorem.
The analogous diffusion identity holds pointwise as well. These are pathwise
identities, including at the exit boundary, and do not assume an SDE.
-/

noncomputable section

namespace ItoPort.CIRStoppedCoefficients

open MeasureTheory Set
open CIRExitTimes CIRLocalCoefficients
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal

variable {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a b : ℝ}

theorem stoppedState_eq_at_cap (T : ℝ≥0) (ω : Ω) :
    stoppedState a b X T ω = X (StoppingApproximation.cap T (exitTime a b X) ω) ω := by
  simp only [stoppedState, stoppedProcess, StoppingApproximation.cap, min_comm]

theorem stoppedState_eq_before {t : ℝ≥0} {ω : Ω}
    (ht : (t : WithTop ℝ≥0) ≤ exitTime a b X ω) : stoppedState a b X t ω = X t ω := by
  simp only [stoppedState, stoppedProcess, min_eq_left ht, WithTop.untopA,
    WithTop.untopD_coe]

theorem masked_clippedDrift_eq (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    CIRPredictable.stoppingMask (exitTime a b X) t ω * clippedDrift a b (X t ω) =
      CIRStoppedMean.driftIntegrand a b X t ω := by
  unfold CIRStoppedMean.driftIntegrand CIRPredictable.stoppingMask
  split_ifs with ht
  · rw [one_mul, one_mul, clippedDrift_eq (state_mem_Icc_until_exit hcont (hinit ω) ht),
      stoppedState_eq_before ht]
    rfl
  · simp

theorem masked_clippedDiffusion_eq (F : ℝ)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    CIRPredictable.stoppingMask (exitTime a b X) t ω * clippedDiffusion F a b (X t ω) =
      CIRPredictable.stoppingMask (exitTime a b X) t ω * diffusion F (stoppedState a b X t ω) := by
  unfold CIRPredictable.stoppingMask
  split_ifs with ht
  · rw [one_mul, one_mul,
      clippedDiffusion_eq (state_mem_Icc_until_exit hcont (hinit ω) ht),
      stoppedState_eq_before ht]
  · simp

theorem integral_masked_clippedDrift_eq (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) (ω : Ω) :
    (∫ t, CIRPredictable.stoppingMask (exitTime a b X) t ω * clippedDrift a b (X t ω)
      ∂timeMeasure_T T) = CIRStoppedMean.stoppedDrift a b X T ω := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => masked_clippedDrift_eq hcont hinit t ω

end ItoPort.CIRStoppedCoefficients
