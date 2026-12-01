import ItoPort.CIRLampertiFunctional
import ItoPort.BrownianStoppingRestartAE
import ItoPort.ActualCIRControl

/-! # Actual fixed-state CIR restart in the supplied Brownian filtration

At any almost-surely finite stopping time at which the actual state is a
fixed positive level, the entire future state path is the concrete canonical
path functional of the original Brownian future. Its law and independence
from the stopped past are conclusions. The driver needs only almost-everywhere
continuity, and the same supplied filtration is preserved during repair.

The exceptional infinite-time event is represented by time zero, using the
proved `finiteTime` representative. No restarted SDE, CIR future law,
independence, or stochastic random-shift identity is an assumption.
-/
noncomputable section
namespace ItoPort.CIRStoppingRestart
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
  (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "τf" => BrownianStoppingRestartAE.finiteTime τ
local notation "future" => BrownianStoppingRestartAE.future (B := B) τ

include hτ hfinite

/-- Identification is simultaneous at every future time and uses the
original Brownian future, even though the state was built from its repair. -/
theorem path_identification
    (hhit : ∀ᵐ ω ∂μ, (S).process (τf ω) ω = a) :
    ∀ᵐ ω ∂μ, ∀ t, (S).process (τf ω + t) ω =
      CIRLampertiFunctional.pathMap F a hF ha (fun s => future s ω) t := by
  have hR := ActualCIRControl.driver_filtered hBF hcont hnull
  have hRcont : ∀ᵐ ω ∂μ, Continuous fun t => ActualCIRControl.driver (μ := μ) B t ω :=
    ae_of_all _ ActualCIRControl.driver_continuous
  have hfuture : HasLaw (fun ω t =>
      ActualCIRControl.driver (μ := μ) B (τf ω + t) ω -
        ActualCIRControl.driver (μ := μ) B (τf ω) ω) gaussianLimit μ := by
    exact BrownianStoppingRestartAE.future_hasLaw hR hRcont hnull hτ hfinite
  have he := CIRLampertiFunctional.restart_identification hR.toIsPreBrownianReal
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous
    F x hF hx ha hhit hfuture
  filter_upwards [he, ActualCIRControl.driver_ae_eq hBF hcont] with ω he hd t
  have ht := he t
  change (S).process (τf ω + t) ω = CIRLampertiFunctional.pathMap F a hF ha
    (fun s => ActualCIRControl.driver (μ := μ) B (τf ω+s) ω -
      ActualCIRControl.driver (μ := μ) B (τf ω) ω) t at ht
  apply ht.trans
  apply congrArg (fun w => CIRLampertiFunctional.pathMap F a hF ha w t)
  funext s
  exact congrArg₂ (fun u v : ℝ => u-v) (hd (τf ω+s)) (hd (τf ω))

/-- The whole actual restarted path has the canonical CIR law at the hit
level. Brownian stopping and Lamperti uniqueness discharge both probabilistic
and SDE-law identification steps. -/
theorem path_hasLaw
    (hhit : ∀ᵐ ω ∂μ, (S).process (τf ω) ω = a) :
    HasLaw (fun ω t => (S).process (τf ω + t) ω)
      (CIRLampertiFunctional.pathLaw F a hF ha) μ := by
  apply ((CIRLampertiFunctional.pathMap_hasLaw F a hF ha).comp
    (BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hfinite)).congr
  filter_upwards [path_identification hBF hcont hnull F x hF hx hτ hfinite ha hhit] with ω he
  exact funext he

include ha in
/-- Every observable measurable in the original stopped past is independent
of the actual entire restarted CIR path. -/
theorem path_indepFun {E : Type*} [MeasurableSpace E] {Z : Ω → E}
    (hZ : Measurable[hτ.measurableSpace] Z)
    (hhit : ∀ᵐ ω ∂μ, (S).process (τf ω) ω = a) :
    IndepFun Z (fun ω t => (S).process (τf ω + t) ω) μ := by
  have hi := (BrownianStoppingRestartAE.indepFun_future hBF hcont hnull hτ hfinite hZ).comp
    measurable_id (CIRLampertiFunctional.pathMap_measurable F a hF ha)
  apply hi.congr (ae_of_all _ (fun _ => rfl))
  filter_upwards [path_identification hBF hcont hnull F x hF hx hτ hfinite ha hhit] with ω he
  exact (funext he).symm

end ItoPort.CIRStoppingRestart
