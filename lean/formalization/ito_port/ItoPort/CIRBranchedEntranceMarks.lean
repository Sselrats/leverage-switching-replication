import ItoPort.CIRBranchedEntranceCycle
import ItoPort.CIRBranchedCycleMarkedMoments
import ItoPort.CIRBranchedRegeneration
import ItoPort.CIRIntegrableIndependentLegs

/-!
# Genuine entrance-zero branched marks and repeated returns

For a strictly positive CIR path the lower event at zero is empty, also after
an arbitrary stopping time. The literal branched recursion is therefore the
three searches beta, upper waypoint, z. Actual Gamma-integrable hitting-leg
marks give its integrable duration, charged reward and absolute variation.
The repeated From recursion has finite completion and restart state z on one
common event. Neither a scale value at zero nor recurrence/moment conclusions
are assumed. Independence of the repeated marks is handled separately by the
same generic stopped-law theorem used for positive lower boundaries.
-/
noncomputable section
namespace ItoPort.CIRBranchedEntranceMarks
open MeasureTheory ProbabilityTheory Set Filter Switching
open MathFin.ItoLocalMartingale
open CIRBranchedCycleTimes CIRBranchedCycleRewards CIRBranchedCycleMarkedMoments
open CIRIntegrableRegenerativeMarks CIRBranchedEntranceCycle
open scoped NNReal Classical

variable {Ω : Type*}

/-- Positivity removes the zero target even at an infinite starting time. -/
theorem exitFrom_zero_eq_hit {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω)
    (beta : ℝ) (τ : Ω → WithTop ℝ≥0) :
    exitFrom X 0 beta τ = ThresholdHittingPolicy.hitAfterStopping X {beta} τ := by
  funext ω
  cases ht : τ ω with
  | top => simp [exitFrom, ThresholdHittingPolicy.hitAfterStopping, ht]
  | coe t =>
    rw [exitFrom, ThresholdHittingPolicy.hitAfterStopping_of_coe {0,beta} ht,
      ThresholdHittingPolicy.hitAfterStopping_of_coe {beta} ht]
    have hn : ∀ s, X s ω ≠ 0 := fun s => (hpos s ω).ne'
    simp [hittingAfter, hn]

theorem lowerEventFrom_zero_empty {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω)
    (beta : ℝ) (τ : Ω → WithTop ℝ≥0) : lowerEventFrom X 0 beta τ = ∅ := by
  ext ω
  change stoppedValue X (exitFrom X 0 beta τ) ω = 0 ↔ False
  exact iff_false_intro ((hpos _ ω).ne')

theorem waypointFrom_zero_eq_hits {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω)
    (beta dL d : ℝ) (τ : Ω → WithTop ℝ≥0) :
    waypointFrom X 0 beta dL d τ = ThresholdHittingPolicy.hitAfterStopping X {d}
      (ThresholdHittingPolicy.hitAfterStopping X {beta} τ) := by
  rw [waypointFrom, lowerEventFrom_zero_empty hpos, piecewise_empty,
    exitFrom_zero_eq_hit hpos]

theorem returnFrom_zero_eq_hits {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω)
    (z beta dL d : ℝ) (τ : Ω → WithTop ℝ≥0) :
    returnFrom X 0 z beta dL d τ = ThresholdHittingPolicy.hitAfterStopping X {z}
      (ThresholdHittingPolicy.hitAfterStopping X {d}
        (ThresholdHittingPolicy.hitAfterStopping X {beta} τ)) := by
  rw [returnFrom, waypointFrom_zero_eq_hits hpos]

/-- Only the middle, upper-waypoint and upper-return sources are used. -/
def legSources (f : Sources) (n : ℕ) : ℝ → ℝ :=
  if n = 0 then f 0 else if n = 1 then f 2 else f 4

def sequentialMark (X : ℝ≥0 → Ω → ℝ) (z beta d : ℝ) (f : Sources) (n : ℕ) :
    Ω → CIRIntegrableRegenerativeMarks.Mark :=
  mark X (legSources f n) (ThresholdHittingPolicy.times X (targets beta d z) n)
    (ThresholdHittingPolicy.times X (targets beta d z) (n+1))

/-- Literal equality with the three actual signed occupation increments. -/
theorem fromReward_zero_eq_sum {X : ℝ≥0 → Ω → ℝ} (hpos : ∀ t ω, 0 < X t ω)
    (z beta dL d : ℝ) (f : Sources) :
    fromReward X 0 z beta dL d f (fun _ => (0 : ℝ≥0)) = fun ω =>
      (sequentialMark X z beta d f 0 ω).2.1 +
      (sequentialMark X z beta d f 1 ω).2.1 +
      (sequentialMark X z beta d f 2 ω).2.1 := by
  have he : exitFrom X 0 beta (fun _ => (0 : ℝ≥0)) =
      ThresholdHittingPolicy.times X (targets beta d z) 1 := by
    rw [exitFrom_zero_eq_hit hpos]
    rfl
  have hs : waypointFrom X 0 beta dL d (fun _ => (0 : ℝ≥0)) =
      ThresholdHittingPolicy.times X (targets beta d z) 2 := by
    rw [waypointFrom_zero_eq_hits hpos]
    rfl
  have hr : returnFrom X 0 z beta dL d (fun _ => (0 : ℝ≥0)) =
      ThresholdHittingPolicy.times X (targets beta d z) 3 := return_zero_eq_times hpos z beta dL d
  funext ω
  dsimp only [fromReward]
  rw [lowerEventFrom_zero_empty hpos]
  simp only [selectedIncrement, indicator_empty, compl_empty, indicator_univ, zero_add]
  rw [hr, hs, he]
  rfl

private theorem greenMean_nonneg {F x y : ℝ} (hF : 1 < F) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ ActualCIRHittingMean.greenMean F x y := by
  rcases lt_trichotomy x y with h | h | h
  · simpa only [ActualCIRHittingMean.greenMean, ite_eq_left h.le] using
      (GreenPoisson.upward_pos hF hx h).le
  · subst y
    simp [ActualCIRHittingMean.greenMean]
  · simpa only [ActualCIRHittingMean.greenMean, ite_eq_right h.not_ge] using
      (GreenPoisson.downward_pos hF hy h).le

section Actual
variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
    (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F z beta : ℝ) (hF : 1 < F) (hz : 0 < z) (hzb : z < beta)
local notation "S" => ActualCIRControl.solution hBF hcont hnull F z hF hz
local notation "hS" => ActualCIRControl.solution_adapted hBF hcont hnull F z hF hz

private theorem hit_finite_state {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {a : ℝ} (ha : 0 < a)
    (hstate : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = a)
    (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (ThresholdHittingPolicy.hitAfterStopping (S).process {b} τ) ω) ω = b := by
  have hf := CIRRegenerativeTimes.hitAfter_finite hBF hcont hnull F z hF hz hτ hfinite ha hstate b hb
  filter_upwards [hf, BrownianStoppingRestartAE.coe_finiteTime_ae hf] with ω hf he
  exact ⟨hf, ThresholdHittingPolicy.finite_hitAfterStopping_mem isClosed_singleton (S).continuous he.symm⟩

include hzb

/-- The actual entrance return can restart after any finite fixed-z stop. -/
theorem from_finite_state (dL d : ℝ) (hd : 0 < d)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hstate : ∀ᵐ ω ∂μ, (S).process (BrownianStoppingRestartAE.finiteTime τ ω) ω = z) :
    ∀ᵐ ω ∂μ, returnFrom (S).process 0 z beta dL d τ ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (returnFrom (S).process 0 z beta dL d τ) ω) ω = z := by
  have hb := hz.trans hzb
  have he := hit_finite_state hBF hcont hnull F z hF hz hτ hfinite hz hstate beta hb
  have heStop := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    (isClosed_singleton (x := beta)) hS (S).continuous hτ
  have hs := hit_finite_state hBF hcont hnull F z hF hz heStop
    (he.mono fun _ h => h.1) hb (he.mono fun _ h => h.2) d hd
  have hsStop := ThresholdHittingPolicy.hitAfterStopping_isStoppingTime
    (isClosed_singleton (x := d)) hS (S).continuous heStop
  have hr := hit_finite_state hBF hcont hnull F z hF hz hsStop
    (hs.mono fun _ h => h.1) hd (hs.mono fun _ h => h.2) z hz
  simpa only [returnFrom_zero_eq_hits (S).positive] using hr

theorem times_finite_state (dL d : ℝ) (hd : 0 < d) (n : ℕ) :
    ∀ᵐ ω ∂μ, CIRBranchedRegeneration.times (S).process 0 z beta dL d n ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (CIRBranchedRegeneration.times (S).process 0 z beta dL d n) ω) ω = z := by
  induction n with
  | zero => exact ae_of_all μ fun ω => ⟨WithTop.coe_ne_top, (S).initial ω⟩
  | succ n ih =>
    exact from_finite_state hBF hcont hnull F z beta hF hz hzb dL d hd
      (CIRBranchedRegeneration.times_stopping hS (S).continuous 0 z beta dL d n)
      (ih.mono fun _ h => h.1) (ih.mono fun _ h => h.2)

theorem all_finite_states (dL d : ℝ) (hd : 0 < d) : ∀ᵐ ω ∂μ, ∀ n,
    CIRBranchedRegeneration.times (S).process 0 z beta dL d n ω ≠ ⊤ ∧
      (S).process (BrownianStoppingRestartAE.finiteTime
        (CIRBranchedRegeneration.times (S).process 0 z beta dL d n) ω) ω = z :=
  ae_all_iff.mpr (times_finite_state hBF hcont hnull F z beta hF hz hzb dL d hd)

/-- Genuine L1 for each of the three selected legs, allowing unbounded sources. -/
theorem sequentialMark_integrable (d : ℝ) (hd : 0 < d)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Integrable (f i) (GammaMeasure.law F))
    (n : ℕ) : Integrable (sequentialMark (S).process z beta d f n) μ := by
  have hfc (n : ℕ) : Continuous (legSources f n) := by
    unfold legSources
    split_ifs <;> apply hf
  have hfi (n : ℕ) : Integrable (legSources f n) (GammaMeasure.law F) := by
    unfold legSources
    split_ifs <;> apply hi
  exact CIRIntegrableIndependentLegs.leg_integrable hBF hcont hnull F z hF hz
    (targets beta d z) (targets_positive (hz.trans hzb) hd hz) (legSources f) hfc hfi n

theorem fromReward_integrable (dL d : ℝ) (hd : 0 < d)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Integrable (f i) (GammaMeasure.law F)) :
    Integrable (fromReward (S).process 0 z beta dL d f (fun _ => (0 : ℝ≥0))) μ := by
  rw [fromReward_zero_eq_sum (S).positive]
  have hi (n : ℕ) := (sequentialMark_integrable hBF hcont hnull F z beta hF hz hzb d hd f hf hi n).snd.fst
  exact ((hi 0).add (hi 1)).add (hi 2)

/-- The literal duration/charged-reward/variation mark is genuinely L1.
The never-used lower waypoint and lower intervention count are arbitrary. -/
theorem integrable (dL d : ℝ) (hd : 0 < d)
    (f : Sources) (hf : ∀ i, Continuous (f i)) (hi : ∀ i, Integrable (f i) (GammaMeasure.law F))
    (cL cU : ℕ) (cost : ℝ) :
    Integrable (fromMark (S).process 0 z beta dL d f cL cU cost (fun _ => (0 : ℝ≥0))) μ := by
  have hm := entrance_duration_mean hBF hcont hnull F z beta hF hz hzb dL d hd
  have hY := fromReward_integrable hBF hcont hnull F z beta hF hz hzb dL d hd f hf hi
  have hV := fromReward_integrable hBF hcont hnull F z beta hF hz hzb dL d hd
    (fun i y => |f i y|) (fun i => (hf i).abs) (fun i => (hi i).abs)
  have hN : Integrable (branchCount (lowerEventFrom (S).process 0 beta (fun _ => (0 : ℝ≥0))) cL cU) μ := by
    rw [lowerEventFrom_zero_empty (S).positive]
    change Integrable (fun ω : Ω => branchCount ∅ cL cU ω) μ
    simpa only [branchCount, indicator_empty, compl_empty, indicator_univ, zero_add] using
      (integrable_const (cU : ℝ) : Integrable (fun _ : Ω => (cU : ℝ)) μ)
  have hL : Integrable (fun ω => StoppingTimeFiniteMean.realTime
      (returnFrom (S).process 0 z beta dL d (fun _ => (0 : ℝ≥0))) ω -
      StoppingTimeFiniteMean.realTime (fun _ => (0 : ℝ≥0)) ω) μ := by
    change Integrable (fun ω => StoppingTimeFiniteMean.realTime
      (returnTime (S).process 0 z beta dL d) ω - 0) μ
    simpa only [sub_zero] using hm.1
  exact hL.prodMk ((hY.sub (hN.const_mul cost)).prodMk (hV.add (hN.const_mul |cost|)))

/-- The nontrivial initial z-to-beta leg makes the actual mean positive. -/
theorem mean_duration_pos (dL d : ℝ) (hd : 0 < d) :
    0 < ∫ ω, StoppingTimeFiniteMean.realTime (returnTime (S).process 0 z beta dL d) ω ∂μ := by
  rw [(entrance_duration_mean hBF hcont hnull F z beta hF hz hzb dL d hd).2]
  have h0 : 0 < ActualCIRHittingMean.greenMean F z beta := by
    simpa only [ActualCIRHittingMean.greenMean, ite_eq_left hzb.le] using
      (GreenPoisson.upward_pos hF hz hzb)
  have h1 := greenMean_nonneg hF (hz.trans hzb) hd
  have h2 := greenMean_nonneg hF hd hz
  linarith

theorem mean_mark_length_pos (dL d : ℝ) (hd : 0 < d)
    (f : Sources) (cL cU : ℕ) (cost : ℝ) :
    0 < ∫ ω, (fromMark (S).process 0 z beta dL d f cL cU cost
      (fun _ => (0 : ℝ≥0)) ω).1 ∂μ := by
  change 0 < ∫ ω, StoppingTimeFiniteMean.realTime (returnTime (S).process 0 z beta dL d) ω - 0 ∂μ
  simpa only [sub_zero] using mean_duration_pos hBF hcont hnull F z beta hF hz hzb dL d hd

end Actual
end ItoPort.CIRBranchedEntranceMarks
