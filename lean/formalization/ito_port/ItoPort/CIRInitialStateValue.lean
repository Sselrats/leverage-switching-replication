import ItoPort.CIRComparison
import ItoPort.CIRInitialStateControl
import ItoPort.CIRTimeBridge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Initial-state independence of actual CIR switching values

The finite-horizon time-product estimates below use genuine integrability
and Fubini. A comparison estimate is explicit in the intermediate adapters;
the final actual-CIR statements discharge it using the same-driver comparison
theorem. Positive switching costs retain policies with infinite expected counts.
-/

noncomputable section
namespace ItoPort.CIRInitialStateValue

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

/-- Exact integration on the port's actual nonnegative-time measure, including T = 0. -/
theorem integral_exp_neg_time (T : ℝ≥0) :
    (∫ t : ℝ≥0, Real.exp (-(t : ℝ)) ∂timeMeasure_T T) = 1 - Real.exp (-(T : ℝ)) := by
  rw [← CIRTimeBridge.intervalIntegral_eq T (fun t => Real.exp (-t)),
    intervalIntegral.integral_comp_neg, integral_exp]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F x y : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (R : CIRConstructedProcess.Solution (μ := μ) hBmeas F y)

/-- The time-product absolute difference is genuinely integrable. -/
theorem abs_sub_integrable_prod (T : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω => |S.process z.1 z.2 - R.process z.1 z.2|)
      ((timeMeasure_T T).prod μ) :=
  ((S.integrable_prod T).sub (R.integrable_prod T)).abs

/-- Intermediate Fubini adapter: the expected-distance identity is explicitly an input here. -/
theorem cumulative_distance_eq_of_mean
    (hmean : ∀ t : ℝ≥0, (∫ ω, |S.process t ω - R.process t ω| ∂μ) =
      Real.exp (-(t : ℝ)) * |x - y|) (T : ℝ≥0) :
    (∫ z : ℝ≥0 × Ω, |S.process z.1 z.2 - R.process z.1 z.2| ∂(timeMeasure_T T).prod μ) =
      (1 - Real.exp (-(T : ℝ))) * |x - y| := by
  rw [integral_prod _ (abs_sub_integrable_prod S R T)]
  simp_rw [hmean]
  rw [integral_mul_const, integral_exp_neg_time]

/-- The cumulative bound needed by the long-run transport, with its input still explicit. -/
theorem cumulative_distance_le_of_mean
    (hmean : ∀ t : ℝ≥0, (∫ ω, |S.process t ω - R.process t ω| ∂μ) =
      Real.exp (-(t : ℝ)) * |x - y|) (T : ℝ≥0) :
    (∫ z : ℝ≥0 × Ω, |S.process z.1 z.2 - R.process z.1 z.2| ∂(timeMeasure_T T).prod μ) ≤
      |x - y| := by
  rw [cumulative_distance_eq_of_mean S R hmean]
  nlinarith [mul_nonneg (Real.exp_pos (-(T : ℝ))).le (abs_nonneg (x - y))]


/-- Exact cumulative distance for two genuine CIR solutions driven by the same Brownian motion. -/
theorem stateDistance_eq (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F) (T : ℝ≥0) :
    CIRInitialStateControl.stateDistance S R T =
      (1 - Real.exp (-(T : ℝ))) * |x - y| :=
  cumulative_distance_eq_of_mean S R
    (CIRComparison.constructed_integral_abs_sub_eq S R hB hBcont hF) T

/-- The cumulative expected distance stays bounded uniformly over every horizon. -/
theorem stateDistance_le (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F) (T : ℝ≥0) :
    CIRInitialStateControl.stateDistance S R T ≤ |x - y| :=
  cumulative_distance_le_of_mean S R
    (CIRComparison.constructed_integral_abs_sub_eq S R hB hBcont hF) T

section Control

variable {Label : Type*} [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  (level fee : Label → ℝ) (eta cost : ℝ)

/-- Same-policy long-run gain equality for actual solutions, including infinite
expected switching counts. No expected-distance or comparison estimate is assumed. -/
theorem gain_eq (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F)
    (hc : 0 < cost) {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain S level fee eta cost hc.le p =
      CIRSwitchingControl.gain R level fee eta cost hc.le p :=
  CIRInitialStateControl.gain_eq S R level fee eta cost
    (stateDistance_le S R hB hBcont hF) hc p

/-- The full actual control value is independent of both the positive initial
state and the prescribed initial menu label. The filtration and menu are shared. -/
theorem value_eq (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) (hF : 0 < F)
    (hc : 0 < cost) (𝓕 : Filtration ℝ≥0 mΩ) (i j : Label) :
    CIRSwitchingControl.value S level fee eta cost hc.le 𝓕 i =
      CIRSwitchingControl.value R level fee eta cost hc.le 𝓕 j := by
  calc
    _ = CIRSwitchingControl.value R level fee eta cost hc.le 𝓕 i :=
      CIRInitialStateControl.value_eq S R level fee eta cost
        (stateDistance_le S R hB hBcont hF) hc 𝓕 i
    _ = _ := PolicyInitializationGain.value_initialLabel_eq R level fee eta cost hc.le 𝓕 i j

/-- Canonical CIR constructions at arbitrary positive initial states have equal
actual same-policy gains. -/
theorem construct_gain_eq (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (F x y : ℝ) (hF : 1 < F) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < cost) {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain
        (CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx)
        level fee eta cost hc.le p =
      CIRSwitchingControl.gain
        (CIRConstructedProcess.construct hB hBmeas hBcont F y hF hy)
        level fee eta cost hc.le p :=
  gain_eq _ _ level fee eta cost hB hBcont (lt_trans zero_lt_one hF) hc p

/-- Canonical actual control values are independent of the positive initial
state and the prescribed initial label. -/
theorem construct_value_eq (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous (fun t => B t ω))
    (F x y : ℝ) (hF : 1 < F) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < cost) (𝓕 : Filtration ℝ≥0 mΩ) (i j : Label) :
    CIRSwitchingControl.value
        (CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx)
        level fee eta cost hc.le 𝓕 i =
      CIRSwitchingControl.value
        (CIRConstructedProcess.construct hB hBmeas hBcont F y hF hy)
        level fee eta cost hc.le 𝓕 j :=
  value_eq _ _ level fee eta cost hB hBcont (lt_trans zero_lt_one hF) hc 𝓕 i j

end Control

section RepairedDriver

variable {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hBcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)

/-- For an a.e.-continuous supplied driver, use one common repaired Brownian
motion for all positive initial states, retaining the original filtration. -/
def repairedSolution (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    CIRConstructedProcess.Solution (μ := μ)
      (FilteredBrownianRepair.repair_measurable hBF) F x :=
  CIRConstructedProcess.construct
    (FilteredBrownianRepair.repair_isFilteredPreBrownian hBF hBcont hnull).toIsPreBrownianReal
    (FilteredBrownianRepair.repair_measurable hBF)
    FilteredBrownianRepair.repair_continuous F x hF hx

/-- The actual repaired-driver construction remains adapted to the supplied
filtration, not just to a separately constructed natural filtration. -/
theorem repairedSolution_adapted (F x : ℝ) (hF : 1 < F) (hx : 0 < x) :
    StronglyAdapted 𝓕 (repairedSolution hBF hBcont hnull F x hF hx).process :=
  CIRConstructedProcess.adapted_to_filtered
    (FilteredBrownianRepair.repair_isFilteredPreBrownian hBF hBcont hnull)
    (FilteredBrownianRepair.repair_measurable hBF)
    FilteredBrownianRepair.repair_continuous hnull F x hF hx

omit [IsProbabilityMeasure μ] in
include hBF hBcont in
/-- The repaired driver agrees with the supplied driver on one event for all
initial states and all times; its definition is independent of the initial state. -/
theorem repaired_driver_ae_eq :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, FilteredBrownianRepair.repair (μ := μ) B t ω = B t ω :=
  FilteredBrownianRepair.repair_ae_eq hBF hBcont

variable {Label : Type*} [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  (level fee : Label → ℝ) (eta cost : ℝ)

/-- Actual same-policy gain equality with merely a.e.-continuous supplied
Brownian paths and the original complete-at-zero filtration. -/
theorem repaired_gain_eq (F x y : ℝ) (hF : 1 < F) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < cost) {initialLabel : Label}
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel) :
    CIRSwitchingControl.gain (repairedSolution hBF hBcont hnull F x hF hx)
        level fee eta cost hc.le p =
      CIRSwitchingControl.gain (repairedSolution hBF hBcont hnull F y hF hy)
        level fee eta cost hc.le p :=
  gain_eq _ _ level fee eta cost
    (FilteredBrownianRepair.repair_isPreBrownianReal hBF hBcont)
    FilteredBrownianRepair.repair_continuous (lt_trans zero_lt_one hF) hc p

/-- Actual full value equality for arbitrary positive initial states and
arbitrary prescribed menu labels with an a.e.-continuous supplied Brownian driver. -/
theorem repaired_value_eq (F x y : ℝ) (hF : 1 < F) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < cost) (i j : Label) :
    CIRSwitchingControl.value (repairedSolution hBF hBcont hnull F x hF hx)
        level fee eta cost hc.le 𝓕 i =
      CIRSwitchingControl.value (repairedSolution hBF hBcont hnull F y hF hy)
        level fee eta cost hc.le 𝓕 j :=
  value_eq _ _ level fee eta cost
    (FilteredBrownianRepair.repair_isPreBrownianReal hBF hBcont)
    FilteredBrownianRepair.repair_continuous (lt_trans zero_lt_one hF) hc 𝓕 i j

end RepairedDriver
end ItoPort.CIRInitialStateValue
