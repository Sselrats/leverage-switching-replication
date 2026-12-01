import ItoPort.CIRStoppingRestart
import ItoPort.ActualCIRHittingMean
import ItoPort.ThresholdCycleShift

/-!
# Actual successive CIR threshold hits and regeneration starts

The positive-level recurrence of every successive hit is derived from the
proved Brownian/CIR restart and actual one-hit Green estimates. Sequential
hitting times, their finiteness, and their attained states are conclusions;
no iid or recurrence premise is assumed for the actual path.
-/

noncomputable section
namespace ItoPort.CIRRegenerativeTimes
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

/-- The first-hit functional of the concrete canonical continuous CIR path. -/
def canonicalHit (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (b : ℝ) :
    (ℝ≥0 → ℝ) → WithTop ℝ≥0 :=
  hittingAfter (CIRLampertiFunctional.canonical F a hF ha).process {b} 0

theorem canonicalHit_measurable (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (b : ℝ) :
    Measurable (canonicalHit F a hF ha b) := by
  let S := CIRLampertiFunctional.canonical F a hF ha
  have h := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime (X := S.process)
    (A := {b}) isClosed_singleton S.adapted S.continuous
    (isStoppingTime_const _ (0 : ℝ≥0))
  convert h.measurable' using 1
  funext ω
  exact (ThresholdHittingPolicy.hitAfterStopping_of_coe (X := S.process) {b} rfl).symm

/-- Actual canonical first hits of all positive levels are finite; the two
Green theorems cover the two directions and the equal-state hit is zero. -/
theorem canonicalHit_finite (F a : ℝ) (hF : 1 < F) (ha : 0 < a) (b : ℝ) (hb : 0 < b) :
    ∀ᵐ w ∂gaussianLimit, canonicalHit F a hF ha b w ≠ ⊤ := by
  let S := CIRLampertiFunctional.canonical F a hF ha
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (CanonicalUpwardHittingMean.firstHit_finite_mean
      isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian continuous_brownian
      F a hF ha b hab).1
  · apply ae_of_all
    intro w
    have he : canonicalHit F a hF ha a w = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      apply le_antisymm
      · exact hittingAfter_le_of_mem bot_le (S.initial w)
      · exact le_hittingAfter w
    rw [he]
    exact WithTop.coe_ne_top
  · have he : CanonicalDownwardHittingMean.firstHit S.process b = canonicalHit F a hF ha b :=
      CanonicalDownwardHittingMean.firstHit_eq_singleton S.continuous
        (fun w => by rw [S.initial]; exact hba.le)
    rw [← he]
    exact (CanonicalDownwardHittingMean.firstHit_finite_mean
      isBrownianReal_brownian.toIsPreBrownianReal measurable_brownian continuous_brownian
      F a hF ha b hb hba).1

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- After an actual fixed-state hit, the next literal threshold time equals
the current time plus the canonical first-hit functional of the actual Brownian future. -/
theorem hitAfter_eq_add {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a) (b : ℝ) :
    ∀ᵐ ω ∂μ, ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ ω =
      (BrownianStoppingRestartAE.finiteTime τ ω : WithTop ℝ≥0) +
        canonicalHit F a hF ha b (fun t => BrownianStoppingRestartAE.future (B := B) τ t ω) := by
  filter_upwards [CIRStoppingRestart.path_identification hBF hcont hnull F x hF hx
    hτ hfinite ha hhit, BrownianStoppingRestartAE.coe_finiteTime_ae hfinite] with ω hp ht
  rw [ThresholdHittingPolicy.hitAfterStopping_of_coe {b} ht.symm]
  have hs := ThresholdCycleShift.hittingAfter_shift (S).continuous
    (BrownianStoppingRestartAE.finiteTime τ) (A := {b}) isClosed_singleton 0 ω
  simp only [add_zero] at hs
  rw [hs]
  apply congrArg (fun t : WithTop ℝ≥0 =>
    (BrownianStoppingRestartAE.finiteTime τ ω : WithTop ℝ≥0) + t)
  exact ThresholdCycleShift.hittingAfter_congr
    (Y := fun t ω => CIRLampertiFunctional.pathMap F a hF ha
      (fun r => BrownianStoppingRestartAE.future (B := B) τ r ω) t) hp {b} 0

/-- Every further positive target is actually reached after an a.s.-finite
fixed-state hit. The future law is supplied by the proved stopping theorem. -/
theorem hitAfter_finite {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (hhit : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a)
    (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ ω ≠ ⊤ := by
  have hW := BrownianStoppingRestartAE.future_hasLaw hBF hcont hnull hτ hfinite
  have hc : ∀ᵐ ω ∂μ, canonicalHit F a hF ha b
      (fun t => BrownianStoppingRestartAE.future (B := B) τ t ω) ≠ ⊤ :=
    ae_of_ae_map hW.aemeasurable (p := fun w => canonicalHit F a hF ha b w ≠ ⊤)
      (by rw [hW.map_eq]; exact canonicalHit_finite F a hF ha b hb)
  filter_upwards [hitAfter_eq_add hBF hcont hnull F x hF hx hτ hfinite ha hhit b, hc]
    with ω he hc
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hc
  rw [he, ← hu, ← WithTop.coe_add]
  exact WithTop.coe_ne_top

/-- Arbitrary positive sequential targets are reached finitely on one
countable common event. These are the original actual policy stopping times. -/
theorem times_finite (z : ℕ → ℝ) (hz : ∀ n, 0 < z n) (n : ℕ) :
    ∀ᵐ ω ∂μ, ThresholdHittingPolicy.times (S).process z n ω ≠ ⊤ := by
  have hstop (n : ℕ) := ThresholdHittingPolicy.times_isStoppingTime z
    (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous n
  induction n with
  | zero => exact ae_of_all μ fun ω => WithTop.coe_ne_top
  | succ n ih =>
    cases n with
    | zero =>
      apply hitAfter_finite hBF hcont hnull F x hF hx (hstop 0) ih hx ?_ (z 0) (hz 0)
      exact ae_of_all μ fun ω => (S).initial ω
    | succ n =>
      apply hitAfter_finite hBF hcont hnull F x hF hx (hstop (n + 1)) ih (hz n) ?_
        (z (n + 1)) (hz (n + 1))
      filter_upwards [ih, BrownianStoppingRestartAE.coe_finiteTime_ae ih] with ω _ ht
      exact ThresholdHittingPolicy.finite_times_succ_eq_target z (S).continuous ht.symm

/-- Simultaneous finiteness for all actual sequential interventions. -/
theorem times_all_finite (z : ℕ → ℝ) (hz : ∀ n, 0 < z n) :
    ∀ᵐ ω ∂μ, ∀ n, ThresholdHittingPolicy.times (S).process z n ω ≠ ⊤ :=
  ae_all_iff.mpr (times_finite hBF hcont hnull F x hF hx z hz)

/-- The actual state at each positive-index hit is its prescribed target. -/
theorem state_at_times (z : ℕ → ℝ) (hz : ∀ n, 0 < z n) (n : ℕ) :
    ∀ᵐ ω ∂μ, (S).process
      (BrownianStoppingRestartAE.finiteTime (ThresholdHittingPolicy.times (S).process z (n + 1)) ω) ω = z n := by
  filter_upwards [BrownianStoppingRestartAE.coe_finiteTime_ae
    (times_finite hBF hcont hnull F x hF hx z hz (n + 1))] with ω ht
  exact ThresholdHittingPolicy.finite_times_succ_eq_target z (S).continuous ht.symm

end Actual
end ItoPort.CIRRegenerativeTimes
