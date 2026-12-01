import ItoPort.BarrierOccupationBound
import ItoPort.MeasureBoundFromBalls

/-! # Absolute continuity of nondegenerate occupation from Itô barriers

The family of smooth-barrier identities supplies the interval bounds used
to dominate the actual restricted occupation pushforward by Lebesgue measure.
Only the active nondegenerate event is restricted; time held after exit is
not erroneously included in the conclusion.
-/

noncomputable section
namespace ItoPort.OccupationAbsoluteContinuity
open MeasureTheory Set Filter Metric
open SmoothAbsBarrier SingletonOccupation

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  {ν : Measure A} {μ : Measure Ω} [IsFiniteMeasure ν] [IsProbabilityMeasure μ]

theorem map_restrict_absolutelyContinuous (x₀ : ℝ)
    {X drift variance : A → ℝ} {Y : Ω → ℝ} {B Q R v : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hv : 0 < v)
    (hX : Measurable X) (hd : Measurable drift) (hq : Measurable variance)
    (hY : Measurable Y) (hdb : ∀ᵐ z ∂ν, |drift z| ≤ B)
    (hqb : ∀ᵐ z ∂ν, variance z ∈ Icc (0 : ℝ) Q)
    (hYb : ∀ᵐ ω ∂μ, |Y ω - x₀| ≤ R)
    {E : Set A} (hE : MeasurableSet E)
    (hnd : ∀ᵐ z ∂ν, z ∈ E → v ≤ variance z)
    (hIto : ∀ c ε : ℝ, 0 < ε → (∫ ω, value c ε (Y ω) ∂μ) =
      value c ε x₀ + ∫ z, generator c ε X drift variance z ∂ν) :
    (ν.restrict E).map X ≪ volume := by
  apply MeasureBoundFromBalls.absolutelyContinuous _
    (C := 1 + 16 * (R + B * ν.real univ) / v) (by positivity)
  intro c r hr
  rw [map_measureReal_apply hX isClosed_closedBall.measurableSet,
    measureReal_restrict_apply (hX isClosed_closedBall.measurableSet)]
  have he := BarrierOccupationBound.event_measure_le c x₀ hr hv hX hd hq hY
    hdb hqb hYb (hIto c r hr)
    ((hX isClosed_closedBall.measurableSet).inter hE)
    (fun z hz => by simpa only [mem_preimage, mem_closedBall, Real.dist_eq] using hz.1)
    (hnd.mono (fun z hz hze => hz hze.2))
  exact he.trans (by nlinarith)

omit [IsFiniteMeasure ν] in
/-- Transfer arbitrary volume-a.e. state facts on the active event. -/
theorem ae_property_of_map_restrict {X : A → ℝ} (hX : Measurable X)
    {E : Set A} (hE : MeasurableSet E)
    (hdom : (ν.restrict E).map X ≪ volume)
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂ν, z ∈ E → p (X z) := by
  have he := ae_of_ae_map hX.aemeasurable (hdom.ae_le hp)
  exact (ae_restrict_iff' hE).mp he

end ItoPort.OccupationAbsoluteContinuity
