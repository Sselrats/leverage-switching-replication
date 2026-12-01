import ItoPort.CIRRegenerativeTimes
import ItoPort.CIRCycleOccupation
import ItoPort.CIRGammaState

/-!
# Actual marked excursions after CIR regeneration starts

A mark consists of elapsed time, actual bounded-test occupation, and the
variation bound given by the test norm times elapsed time. The canonical
mark is constructed on the genuine continuous CIR realization. The actual
mark after a fixed-state stopping time is identified with that measurable
functional of the actual Brownian future, giving its law and independence.
-/

noncomputable section
namespace ItoPort.CIRRegenerativeMarks
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology BoundedContinuousFunction

abbrev Mark := ℝ × ℝ × ℝ

/-- Apply the bounded positive-state test to an actual positive state path. -/
def rate {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (f : CIRFeller.State →ᵇ ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := CIRGammaState.lift f (X t ω)

theorem rate_continuous {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, Continuous (fun t => X t ω)) (hpos : ∀ t ω, 0 < X t ω)
    (f : CIRFeller.State →ᵇ ℝ) (ω : Ω) : Continuous (fun t => rate X f t ω) :=
  CIRGammaState.lift_comp_continuous f (hX ω) (fun t => hpos t ω)

theorem rate_adapted {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (f : CIRFeller.State →ᵇ ℝ) :
    StronglyAdapted 𝓕 (rate X f) := fun t =>
  ((CIRGammaState.lift_measurable f).comp (hX t).measurable).stronglyMeasurable

/-- Literal completed mark between two extended stopping times. -/
def mark {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (f : CIRFeller.State →ᵇ ℝ)
    (σ τ : Ω → WithTop ℝ≥0) (ω : Ω) : Mark :=
  let L := StoppingTimeFiniteMean.realTime τ ω - StoppingTimeFiniteMean.realTime σ ω
  (L, CIRCycleOccupation.atStop (rate X f) τ ω - CIRCycleOccupation.atStop (rate X f) σ ω, ‖f‖ * L)

/-- Every completed actual mark belongs to the later stopped past. -/
theorem mark_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) (hpos : ∀ t ω, 0 < X t ω)
    (f : CIRFeller.State →ᵇ ℝ) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (hστ : σ ≤ τ) :
    Measurable[hτ.measurableSpace] (mark X f σ τ) := by
  have hL : Measurable[hτ.measurableSpace]
      (fun ω => StoppingTimeFiniteMean.realTime τ ω - StoppingTimeFiniteMean.realTime σ ω) :=
    (hτ.measurable.untopD 0).coe_nnreal_real.sub
      ((hσ.measurable.untopD 0).coe_nnreal_real.mono
        (hσ.measurableSpace_mono hτ hστ) le_rfl)
  exact hL.prodMk ((CIRCycleOccupation.increment_measurable (rate_adapted hX f)
    (rate_continuous hcont hpos f) hσ hτ hστ).prodMk (hL.const_mul ‖f‖))

/-- The canonical mark is a measurable random variable on the canonical
Gaussian space, rather than a presumed hitting functional on arbitrary paths. -/
def canonicalMark (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (b : ℝ)
    (f : CIRFeller.State →ᵇ ℝ) (w : ℝ≥0 → ℝ) : Mark :=
  let τ := CIRRegenerativeTimes.canonicalHit F a hF ha b
  let L := StoppingTimeFiniteMean.realTime τ w
  (L, CIRCycleOccupation.atStop (rate (CIRLampertiFunctional.canonical F a hF ha).process f) τ w,
    ‖f‖ * L)

theorem canonicalMark_measurable (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (b : ℝ)
    (f : CIRFeller.State →ᵇ ℝ) : Measurable (canonicalMark F a hF ha b f) := by
  let S := CIRLampertiFunctional.canonical F a hF ha
  let τ := CIRRegenerativeTimes.canonicalHit F a hF ha b
  have hτ : IsStoppingTime (augFiltration (μ := gaussianLimit) measurable_brownian) τ := by
    have h := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (X := S.process)
      (A := {b}) isClosed_singleton S.adapted S.continuous (isStoppingTime_const _ (0 : ℝ≥0))
    convert h using 1
    funext w
    exact (ThresholdHittingPolicy.hitAfterStopping_of_coe (X := S.process) {b} rfl).symm
  have hL : Measurable (StoppingTimeFiniteMean.realTime τ) :=
    (hτ.measurable'.untopD 0).coe_nnreal_real
  have hY : Measurable (CIRCycleOccupation.atStop (rate S.process f) τ) :=
    (CIRCycleOccupation.atStop_measurable (rate_adapted S.adapted f)
      (rate_continuous S.continuous S.positive f) hτ).mono hτ.measurableSpace_le le_rfl
  exact hL.prodMk (hY.prodMk (hL.const_mul ‖f‖))

def canonicalMarkLaw (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (b : ℝ)
    (f : CIRFeller.State →ᵇ ℝ) : Measure Mark :=
  gaussianLimit.map (canonicalMark F a hF ha b f)

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Actual elapsed time and occupation after a fixed-state hit agree with
one canonical measurable mark of the actual Brownian future. -/
theorem mark_eq_canonical {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a)
    (b : ℝ) (hb : 0 < b) (f : CIRFeller.State →ᵇ ℝ) :
    mark (S).process f τ (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) =ᵐ[μ]
      (fun ω => canonicalMark F a hF ha b f
        (fun t => BrownianStoppingRestartAE.future (B := B) τ t ω)) := by
  let ρ := ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ
  let W : Ω → ℝ≥0 → ℝ := fun ω t => BrownianStoppingRestartAE.future (B := B) τ t ω
  filter_upwards [CIRRegenerativeTimes.hitAfter_eq_add hBF hcont hnull F x hF hx hτ hfinite ha hhit b,
    CIRRegenerativeTimes.hitAfter_finite hBF hcont hnull F x hF hx hτ hfinite ha hhit b hb,
    CIRStoppingRestart.path_identification hBF hcont hnull F x hF hx hτ hfinite ha hhit]
    with ω he hρ hp
  let s := BrownianStoppingRestartAE.finiteTime τ ω
  have hc : CIRRegenerativeTimes.canonicalHit F a hF ha b (W ω) ≠ ⊤ := by
    intro hc
    rw [hc, add_top] at he
    exact hρ he
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hc
  have hρeq : ρ ω = ((s + t : ℝ≥0) : WithTop ℝ≥0) := by
    change ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ ω = _
    rw [he]
    change (s : WithTop ℝ≥0) + CIRRegenerativeTimes.canonicalHit F a hF ha b (W ω) = _
    rw [← ht, ← WithTop.coe_add]
  have hlen : StoppingTimeFiniteMean.realTime ρ ω - StoppingTimeFiniteMean.realTime τ ω = (t : ℝ) := by
    change (((ρ ω).untopD 0 : ℝ≥0) : ℝ) - (s : ℝ) = (t : ℝ)
    rw [hρeq, WithTop.untopD_coe, NNReal.coe_add]
    ring
  have hY : CIRCycleOccupation.atStop (rate (S).process f) ρ ω -
      CIRCycleOccupation.atStop (rate (S).process f) τ ω =
      CIRCycleOccupation.atStop (rate (CIRLampertiFunctional.canonical F a hF ha).process f)
        (CIRRegenerativeTimes.canonicalHit F a hF ha b) (W ω) := by
    rw [CIRCycleOccupation.atStop_eq_integral, CIRCycleOccupation.atStop_eq_integral,
      CIRCycleOccupation.atStop_eq_integral, hρeq, WithTop.untopD_coe, ← ht, WithTop.untopD_coe]
    have hadd := CIRCycleOccupation.primitive_add
      (rate_continuous (S).continuous (S).positive f) s t ω
    change (∫ r, rate (S).process f r ω ∂timeMeasure_T (s + t)) =
      (∫ r, rate (S).process f r ω ∂timeMeasure_T s) +
        ∫ r, rate (S).process f (s + r) ω ∂timeMeasure_T t at hadd
    change (∫ r, rate (S).process f r ω ∂timeMeasure_T (s + t)) -
      (∫ r, rate (S).process f r ω ∂timeMeasure_T s) = _
    rw [hadd, add_sub_cancel_left]
    apply integral_congr_ae
    exact ae_of_all _ fun r => congrArg (CIRGammaState.lift f) (hp r)
  have hcanonL : StoppingTimeFiniteMean.realTime (CIRRegenerativeTimes.canonicalHit F a hF ha b)
      (W ω) = (t : ℝ) := by
    change (((CIRRegenerativeTimes.canonicalHit F a hF ha b (W ω)).untopD 0 : ℝ≥0) : ℝ) = _
    rw [← ht, WithTop.untopD_coe]
  apply Prod.ext
  · exact hlen.trans hcanonL.symm
  · apply Prod.ext hY
    exact congrArg (‖f‖ * ·) (hlen.trans hcanonL.symm)

/-- The law of an actual post-hit excursion mark is the fixed canonical law. -/
theorem mark_hasLaw {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a)
    (b : ℝ) (hb : 0 < b) (f : CIRFeller.State →ᵇ ℝ) :
    HasLaw (mark (S).process f τ (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ))
      (canonicalMarkLaw F a hF ha b f) μ := by
  have hM : HasLaw (canonicalMark F a hF ha b f) (canonicalMarkLaw F a hF ha b f) gaussianLimit :=
    ⟨(canonicalMark_measurable F a hF ha b f).aemeasurable, rfl⟩
  exact (hM.comp (BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hfinite)).congr
    (mark_eq_canonical hBF hcont hnull F x hF hx hτ hfinite ha hhit b hb f)

/-- A genuine completed post-hit mark is independent of every stopped-past
observable. The mark's law and this independence are proved conclusions. -/
theorem mark_indepFun {E : Type*} [MeasurableSpace E]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a)
    (b : ℝ) (hb : 0 < b) (f : CIRFeller.State →ᵇ ℝ)
    {Z : Ω → E} (hZ : Measurable[hτ.measurableSpace] Z) :
    IndepFun Z (mark (S).process f τ (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ)) μ := by
  have hi := (BrownianStoppingRestartAE.indepFun_future hBF hcont hnull hτ hfinite hZ).comp
    measurable_id (canonicalMark_measurable F a hF ha b f)
  exact hi.congr EventuallyEq.rfl
    (mark_eq_canonical hBF hcont hnull F x hF hx hτ hfinite ha hhit b hb f).symm

end Actual
end ItoPort.CIRRegenerativeMarks
