import MathFin.Foundations.ItoIntegralCLM
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Continuous paths determined by ordinary finite-horizon product measure

The actual nonnegative-time measure is positive on every nonempty open set.
Consequently, a.e. equality for its restriction to a positive-length horizon
determines continuous paths at every time in the closed horizon, including
both endpoints. Fubini gives the corresponding single-event statement for
ordinary time × probability a.e. equality. Only an s-finite spatial measure
is required.

At a zero horizon the time measure is zero, so the general theorem requires
an explicit a.e. initial-value equality. No product-a.e. representative is
evaluated at an exceptional fixed time or at a random time. The two auxiliary
measure instances are local to this file.
-/

noncomputable section

namespace ItoPort.ContinuousPathEquality

open MeasureTheory Filter Set Topology
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal

local instance timeMeasure_nullSingleton : NullSingletonClass timeMeasure where
  measure_singleton := timeMeasure_singleton

/-- Every relative open neighborhood in `ℝ≥0`, also at zero, contains a
positive-length half-open interval measured by the actual time measure. -/
local instance timeMeasure_openPos : timeMeasure.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hxy, hsub⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds hx) (exists_gt x)
    obtain ⟨z, hxz, hzy⟩ := exists_between hxy
    have hinterval : Ioc x z ⊆ U := by
      intro t ht
      exact hsub ⟨ht.1.le, ht.2.trans_lt hzy⟩
    have hpos : 0 < timeMeasure (Ioc x z) := by
      rw [timeMeasure_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr hxz))
    exact ne_of_gt (hpos.trans_le (measure_mono hinterval))

/-- The deterministic endpoint-inclusive equality uses actual full support of
the time measure; equality at zero is derived when the horizon is positive. -/
theorem eqOn_of_time_ae_of_pos (T : ℝ≥0) (hT : 0 < T) {f g : ℝ≥0 → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hfg : f =ᵐ[timeMeasure_T T] g) : EqOn f g (Icc 0 T) := by
  have hfg' : f =ᵐ[timeMeasure.restrict (Icc 0 T)] g := by
    simpa only [timeMeasure_T, restrict_Ioc_eq_restrict_Icc] using hfg
  exact Measure.eqOn_Icc_of_ae_eq timeMeasure hT.ne hfg' hf hg

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SFinite μ]

/-- On a positive horizon, ordinary product-a.e. equality of a.e. continuous
paths gives one common event on which every horizon time agrees. -/
theorem eq_on_horizon_of_product_ae_of_pos (T : ℝ≥0) (hT : 0 < T)
    (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hY : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Y t ω) (Icc 0 T))
    (hXY : Function.uncurry X =ᵐ[(timeMeasure_T T).prod μ] Function.uncurry Y) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = Y t ω := by
  have hslices := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hXY)
  filter_upwards [hX, hY, hslices] with ω hXω hYω hXYω
  have htime : (fun t => X t ω) =ᵐ[timeMeasure_T T] fun t => Y t ω := hXYω
  intro t ht
  exact eqOn_of_time_ae_of_pos T hT hXω hYω htime ⟨bot_le, ht⟩

/-- Initial equality handles the degenerate horizon, where product-a.e.
equality alone is vacuous. All continuity and initial assumptions may hold
only almost everywhere in the spatial variable. -/
theorem eq_on_horizon_of_product_ae (T : ℝ≥0) (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T))
    (hY : ∀ᵐ ω ∂μ, ContinuousOn (fun t => Y t ω) (Icc 0 T))
    (hzero : X 0 =ᵐ[μ] Y 0)
    (hXY : Function.uncurry X =ᵐ[(timeMeasure_T T).prod μ] Function.uncurry Y) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = Y t ω := by
  by_cases hT : T = 0
  · subst T
    filter_upwards [hzero] with ω hω t ht
    have ht0 : t = 0 := le_antisymm ht bot_le
    simpa only [ht0] using hω
  · exact eq_on_horizon_of_product_ae_of_pos T (lt_of_le_of_ne bot_le (Ne.symm hT))
      X Y hX hY hXY

/-- Convenience form for everywhere-continuous finite-horizon solutions. -/
theorem eq_on_horizon_of_product_ae_of_continuous (T : ℝ≥0) (X Y : ℝ≥0 → Ω → ℝ)
    (hX : ∀ ω, Continuous (fun t => X t ω))
    (hY : ∀ ω, Continuous (fun t => Y t ω))
    (hzero : X 0 =ᵐ[μ] Y 0)
    (hXY : Function.uncurry X =ᵐ[(timeMeasure_T T).prod μ] Function.uncurry Y) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → X t ω = Y t ω :=
  eq_on_horizon_of_product_ae T X Y
    (ae_of_all μ fun ω => (hX ω).continuousOn)
    (ae_of_all μ fun ω => (hY ω).continuousOn) hzero hXY

end ItoPort.ContinuousPathEquality
