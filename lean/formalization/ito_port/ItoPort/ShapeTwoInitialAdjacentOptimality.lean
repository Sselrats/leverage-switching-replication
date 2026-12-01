import ItoPort.ShapeTwoZeroAnchor
import ItoPort.ShapeTwoWideCover
import ItoPort.ShapeTwoNNOverlapCover

/-!
# Actual adjacent optimality on the complete initial cost interval

The singular zero-cost neighborhood, finite wide-quadratic cover through
exact first band contact, and finite overlapping-band cover meet without
gaps. Every numerical condition has been proved by the imported kernel
certificates. Zero cost itself is not part of this statement.
-/

noncomputable section
namespace ItoPort.ShapeTwoInitialAdjacentOptimality
open Switching Set MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Genuine full-class value equality, adjacent-subclass equality, and
actual adjacent attainment for every positive cost at most 0.0607. -/
theorem adjacent_optimal
    (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ outcome, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hcle : c ≤ 607/10000) (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal
      (CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont 2 x (by norm_num) hx)
      c hc.le 𝓕 initial := by
  by_cases hsmall : c ≤ 1/10000000
  · exact ShapeTwoZeroAnchor.adjacent_optimal hBF hBmeas hBcont hnull hx hc hsmall initial
  · by_cases htouch : c ≤ ShapeTwoBandTouch.touchCost
    · exact ShapeTwoWideCover.adjacent_optimal hBF hBmeas hBcont hnull x hx
        ⟨(lt_of_not_ge hsmall).le,htouch⟩ initial
    · exact ShapeTwoNNOverlapCover.adjacent_optimal hBF hBmeas hBcont hnull x hx
        (lt_of_not_ge htouch) hcle initial

/-- The complete initial interval on the original a.e.-continuous Brownian
basis, with the same filtration and the already proved driver repair. -/
theorem adjacent_optimal_ae_driver
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ outcome ∂μ, Continuous fun t => B t outcome)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
    {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hcle : c ≤ 607/10000) (initial : Fin 3) :
    ShapeTwoNNTransition.LeftOptimal
      (ActualCIRControl.solution hBF hcont hnull 2 x (by norm_num) hx) c hc.le 𝓕 initial :=
  adjacent_optimal (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    hnull hx hc hcle initial

end ItoPort.ShapeTwoInitialAdjacentOptimality
