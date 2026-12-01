import ItoPort.FourThresholdOccupationRenewal
import ItoPort.CIRCanonicalHittingMean
import ItoPort.CIRStoppingRestartEvent

/-! Actual four-threshold high-mode occupation up to the first upper hit.

The canonical mean below is an integral of the literal counted policy. Its
measurability and genuine L1 are proved from the constructed path and first-hit
mean. Stopped-event restart then transfers this observable to the original
supplied Brownian filtration, including the first high-mode renewal equation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRFourThresholdOccupation
open MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology
open FourThresholdOccupationRenewal

def canonicalMean (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    (gamma a zeta beta : ℝ) (k : Fin 3) : ℝ :=
  ∫ w, untilUpper (CIRLampertiFunctional.canonical F x hF hx).process
    gamma a zeta beta (fun _ => k) w ∂gaussianLimit

theorem canonical_measurable (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    (gamma a zeta beta : ℝ) (k : Fin 3) :
    Measurable (untilUpper (CIRLampertiFunctional.canonical F x hF hx).process
      gamma a zeta beta (fun _ => k)) := by
  let S := CIRLampertiFunctional.canonical F x hF hx
  apply untilUpper_measurable
  · exact CIRRegenerativeTimes.canonicalHit_measurable F x hF hx beta
  · intro n _
    exact (FourThresholdPolicy.times_isStoppingTime gamma a zeta beta (fun _ => k)
      S.adapted S.continuous measurable_const n).measurable'
  · intro n
    have ht := FourThresholdPolicy.times_isStoppingTime gamma a zeta beta (fun _ => k)
      S.adapted S.continuous measurable_const n
    exact (FourThresholdPolicy.labels_measurable_at gamma a zeta beta (fun _ => k)
      S.adapted S.continuous measurable_const n).mono ht.measurableSpace_le le_rfl

theorem canonical_integrable (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    (gamma a zeta beta : ℝ) (hb : 0 < beta) (k : Fin 3) :
    Integrable (untilUpper (CIRLampertiFunctional.canonical F x hF hx).process
      gamma a zeta beta (fun _ => k)) gaussianLimit := by
  apply (CIRCanonicalHittingMean.finite_mean F x hF hx beta hb).1.mono'
    (canonical_measurable F x hF hx gamma a zeta beta k).aestronglyMeasurable
  apply ae_of_all
  intro w
  have h := untilUpper_bounds (X := (CIRLampertiFunctional.canonical F x hF hx).process)
    gamma a zeta beta (fun _ => k) w
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

theorem canonical_functional_eq (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    (gamma a zeta beta : ℝ) (k : Fin 3) :
    (fun w => functional gamma a zeta beta k (CIRLampertiFunctional.pathMap F x hF hx w)) =
      untilUpper (CIRLampertiFunctional.canonical F x hF hx).process gamma a zeta beta (fun _ => k) := by
  funext w
  exact functional_eq (X := (CIRLampertiFunctional.canonical F x hF hx).process)
    gamma a zeta beta k w

theorem canonical_functional_measurable (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    (gamma a zeta beta : ℝ) (k : Fin 3) :
    Measurable (fun w => functional gamma a zeta beta k
      (CIRLampertiFunctional.pathMap F x hF hx w)) := by
  rw [canonical_functional_eq]
  exact canonical_measurable F x hF hx gamma a zeta beta k

theorem canonical_functional_integrable (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    (gamma a zeta beta : ℝ) (hb : 0 < beta) (k : Fin 3) :
    Integrable (fun w => functional gamma a zeta beta k
      (CIRLampertiFunctional.pathMap F x hF hx w)) gaussianLimit := by
  rw [canonical_functional_eq]
  exact canonical_integrable F x hF hx gamma a zeta beta hb k

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

theorem expected_shift_on_event
    (gamma a zeta beta : ℝ) (hb : 0 < beta) (k : Fin 3)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {y : ℝ} (hy : 0 < y) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A)
    (hhit : ∀ᵐ ω ∂μ, ω ∈ A → (S).process
      (BrownianStoppingRestartAE.finiteTime τ ω) ω = y) :
    Integrable (A.indicator (untilUpper
      (ThresholdCycleShift.shift (S).process (BrownianStoppingRestartAE.finiteTime τ))
      gamma a zeta beta (fun _ => k))) μ ∧
    (∫ ω, A.indicator (untilUpper
      (ThresholdCycleShift.shift (S).process (BrownianStoppingRestartAE.finiteTime τ))
      gamma a zeta beta (fun _ => k)) ω ∂μ) =
      μ.real A * canonicalMean F y hF hy gamma a zeta beta k := by
  have he := CIRStoppingRestartEvent.expected_functional_on_event
    hBF hcont hnull F x hF hx hτ hfinite hy hA hhit
    (canonical_functional_measurable F y hF hy gamma a zeta beta k)
    (canonical_functional_integrable F y hF hy gamma a zeta beta hb k)
  have hobs : (fun ω => functional gamma a zeta beta k
      (fun t => (S).process (BrownianStoppingRestartAE.finiteTime τ ω + t) ω)) =
      untilUpper (ThresholdCycleShift.shift (S).process (BrownianStoppingRestartAE.finiteTime τ))
        gamma a zeta beta (fun _ => k) := by
    funext ω
    exact functional_eq
      (X := ThresholdCycleShift.shift (S).process (BrownianStoppingRestartAE.finiteTime τ))
      gamma a zeta beta k ω
  rw [hobs, canonical_functional_eq] at he
  exact he

theorem actual_integrable_mean (gamma a zeta beta : ℝ) (hb : 0 < beta) (k : Fin 3) :
    Integrable (untilUpper (S).process gamma a zeta beta (fun _ => k)) μ ∧
      (∫ ω, untilUpper (S).process gamma a zeta beta (fun _ => k) ω ∂μ) =
        canonicalMean F x hF hx gamma a zeta beta k := by
  have he := expected_shift_on_event hBF hcont hnull F x hF hx
    gamma a zeta beta hb k (isStoppingTime_const 𝓕 (0 : ℝ≥0))
    (ae_of_all _ fun _ => WithTop.coe_ne_top) hx (A := univ) MeasurableSet.univ
    (ae_of_all _ fun ω _ => (S).initial ω)
  have hs : ThresholdCycleShift.shift (S).process
      (BrownianStoppingRestartAE.finiteTime (fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0))) =
      (S).process := by
    funext t ω
    simp [ThresholdCycleShift.shift, BrownianStoppingRestartAE.finiteTime]
  rw [hs] at he
  simpa only [indicator_univ, probReal_univ, one_mul] using he

/-- Literal first upward leg plus the mean of the restarted middle mode. -/
theorem high_expected (gamma a zeta beta : ℝ) (hga : gamma < a)
    (haz : a < zeta) (hzb : zeta < beta) (hxz : x ≤ zeta) :
    (∫ ω, untilUpper (S).process gamma a zeta beta (fun _ => 2) ω ∂μ) =
      ActualCIRHittingMean.greenMean F x zeta +
        canonicalMean F zeta hF (hx.trans_le hxz) gamma a zeta beta 1 := by
  let τ := ActualCIRHittingMean.firstHit hBF hcont hnull F x hF hx zeta
  let s := BrownianStoppingRestartAE.finiteTime τ
  have ht := ActualCIRHittingMean.firstHit_isStoppingTime hBF hcont hnull F x hF hx zeta
  have hm := ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F x hF hx zeta
    (hx.trans_le hxz)
  have hf := BrownianStoppingRestartAE.coe_finiteTime_ae hm.1
  have hh : ∀ᵐ ω ∂μ, (S).process (s ω) ω = zeta := by
    filter_upwards [hf] with ω hw
    exact ThresholdHittingPolicy.finite_hittingAfter_mem isClosed_singleton (S).continuous hw.symm
  have he := expected_shift_on_event hBF hcont hnull F x hF hx gamma a zeta beta
    ((hx.trans_le hxz).trans hzb) 1 ht hm.1 (hx.trans_le hxz)
    (A := univ) MeasurableSet.univ (hh.mono fun _ h _ => h)
  simp only [indicator_univ, probReal_univ, one_mul] at he
  have hbeta := (ActualCIRHittingMean.firstHit_finite_mean hBF hcont hnull F x hF hx beta
    ((hx.trans_le hxz).trans hzb)).1
  have hid : untilUpper (S).process gamma a zeta beta (fun _ => 2) =ᵐ[μ]
      fun ω => (s ω : ℝ) + untilUpper (ThresholdCycleShift.shift (S).process s)
        gamma a zeta beta (fun _ => 1) ω := by
    filter_upwards [hf, hbeta] with ω hw hb
    obtain ⟨T,hT⟩ := WithTop.ne_top_iff_exists.mp hb
    apply high_restart gamma a zeta beta hga haz hzb (S).continuous s
      (by rw [(S).initial]; exact hxz) ?_ hT.symm
    rw [FourThresholdCycleRotation.first_time,
      ThresholdHittingPolicy.hitAfterStopping_of_coe {zeta}
        («S» := fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0)) (ω := ω) rfl]
    exact hw.symm
  have hsi : Integrable (fun ω => (s ω : ℝ)) μ := hm.2.1
  have hzi : Integrable (untilUpper (ThresholdCycleShift.shift (S).process s)
      gamma a zeta beta (fun _ => 1)) μ := he.1
  have hsmean : (∫ ω, (s ω : ℝ) ∂μ) = ActualCIRHittingMean.greenMean F x zeta := hm.2.2
  have hzmean : (∫ ω, untilUpper (ThresholdCycleShift.shift (S).process s)
      gamma a zeta beta (fun _ => 1) ω ∂μ) =
      canonicalMean F zeta hF (hx.trans_le hxz) gamma a zeta beta 1 := he.2
  rw [integral_congr_ae hid, integral_add hsi hzi, hsmean, hzmean]

end ItoPort.CIRFourThresholdOccupation
