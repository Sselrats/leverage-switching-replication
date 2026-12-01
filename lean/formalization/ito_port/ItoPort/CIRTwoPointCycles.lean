import ItoPort.CIRIndependentLegs
import ItoPort.PairedIndependentMarks
import ItoPort.RegenerativeOccupationBound

/-!
# Actual bounded-test CIR regeneration cycles

The original successive threshold hits alternate between two fixed positive
levels. Pairing their proved independent marks gives actual iid full cycles,
including the initial entry segment. Genuine Green moments and the literal
unfinished-cycle bound then give the expected occupation limit. The result
is for bounded continuous tests; no affine unbounded reward claim is made.
-/

noncomputable section
namespace ItoPort.CIRTwoPointCycles
open Switching MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoLocalMartingale
open scoped NNReal Topology BoundedContinuousFunction
open CIRRegenerativeMarks CIRIndependentLegs

/-- Entry at `a`, then alternate `b,a,b,a,...`. -/
def target (a b : ℝ) (n : ℕ) : ℝ := if n % 2 = 0 then a else b

@[simp] theorem target_even (a b : ℝ) (n : ℕ) : target a b (2 * n) = a := by
  simp [target]

@[simp] theorem target_odd (a b : ℝ) (n : ℕ) : target a b (2 * n + 1) = b := by
  simp [target, Nat.add_mod]

theorem target_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    0 < target a b n := by
  unfold target
  split_ifs <;> linarith

theorem target_gap {a b : ℝ} (hab : a < b) (n : ℕ) :
    b - a ≤ |target a b (n + 1) - target a b n| := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · simp [target, Nat.add_mod, hn, abs_of_pos (sub_pos.mpr hab)]
  · simp [target, Nat.add_mod, hn, abs_of_neg (sub_neg.mpr hab)]

/-- The actual returns to the entry level, with the initial entry retained. -/
def startTime {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (a b : ℝ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (ThresholdHittingPolicy.times X (target a b) (2 * n + 1) ω).untopD 0

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx

/-- Entry followed by the literal sums of each up/down pair of leg marks. -/
def cycles (a b : ℝ) (f : CIRFeller.State →ᵇ ℝ) : ℕ → Ω → Mark :=
  PairedIndependentMarks.block (leg hBF hcont hnull F x hF hx (target a b) f)

/-- Pairing preserves exactly the actual duration and occupation increments,
including on exceptional paths where the prescribed representative is zero. -/
theorem cycles_eq_marks (a b : ℝ) (f : CIRFeller.State →ᵇ ℝ) :
    cycles hBF hcont hnull F x hF hx a b f =
      RegenerativeOccupationBound.marks (rate (S).process f)
        (startTime (S).process a b) ‖f‖ := by
  funext n ω
  cases n with
  | zero =>
    change mark (S).process f (fun _ => 0)
      (ThresholdHittingPolicy.times (S).process (target a b) 1) ω = _
    unfold mark
    rw [CIRCycleOccupation.atStop_eq_integral, CIRCycleOccupation.atStop_eq_integral]
    simp only [StoppingTimeFiniteMean.realTime, WithTop.untopD_zero, NNReal.coe_zero,
      sub_zero]
    change (_, CIRCycleOccupation.primitive (rate (S).process f) _ ω -
      CIRCycleOccupation.primitive (rate (S).process f) 0 ω, _) = _
    rw [CIRCycleOccupation.primitive_zero, sub_zero]
    rfl
  | succ n =>
    have hi : 2 * (n + 1) + 1 = 2 * n + 2 + 1 := by omega
    simp only [cycles, PairedIndependentMarks.block, leg, mark,
      RegenerativeOccupationBound.marks, startTime, hi,
      CIRCycleOccupation.atStop_eq_integral, StoppingTimeFiniteMean.realTime]
    apply Prod.ext
    · dsimp
      ring
    · apply Prod.ext <;> dsimp [CIRCycleOccupation.primitive] <;> ring

theorem starts_monotone {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ ω ∂μ, Monotone (fun n => startTime (S).process a b n ω) := by
  filter_upwards [CIRRegenerativeTimes.times_all_finite hBF hcont hnull F x hF hx
    (target a b) (target_pos ha hab)] with ω hf
  have he (n : ℕ) :
      (((ThresholdHittingPolicy.times (S).process (target a b) n ω).untopD 0 : ℝ≥0) :
        WithTop ℝ≥0) = ThresholdHittingPolicy.times (S).process (target a b) n ω := by
    cases hn : ThresholdHittingPolicy.times (S).process (target a b) n ω with
    | top => exact (hf n hn).elim
    | coe t => rfl
  intro n m hnm
  apply WithTop.coe_le_coe.mp
  change (((ThresholdHittingPolicy.times (S).process (target a b) (2 * n + 1) ω).untopD 0 :
    ℝ≥0) : WithTop ℝ≥0) ≤
    (((ThresholdHittingPolicy.times (S).process (target a b) (2 * m + 1) ω).untopD 0 :
      ℝ≥0) : WithTop ℝ≥0)
  rw [he, he]
  exact ThresholdHittingPolicy.times_mono (target a b) ω (by omega)

theorem starts_unbounded {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < startTime (S).process a b n ω := by
  filter_upwards [CIRRegenerativeTimes.times_all_finite hBF hcont hnull F x hF hx
    (target a b) (target_pos ha hab)] with ω hf
  have he (n : ℕ) :
      (((ThresholdHittingPolicy.times (S).process (target a b) n ω).untopD 0 : ℝ≥0) :
        WithTop ℝ≥0) = ThresholdHittingPolicy.times (S).process (target a b) n ω := by
    cases hn : ThresholdHittingPolicy.times (S).process (target a b) n ω with
    | top => exact (hf n hn).elim
    | coe t => rfl
  intro T
  obtain ⟨n, hn⟩ := ThresholdHittingPolicy.times_noAccumulation (target a b)
    (S).continuous (sub_pos.mpr hab) (target_gap hab) ω T
  refine ⟨n + 1, ?_⟩
  apply WithTop.coe_lt_coe.mp
  change (T : WithTop ℝ≥0) <
    (((ThresholdHittingPolicy.times (S).process (target a b) (2 * (n + 1) + 1) ω).untopD 0 :
      ℝ≥0) : WithTop ℝ≥0)
  rw [he]
  exact hn (2 * (n + 1)) (by omega)

theorem cycles_measurable (a b : ℝ) (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    Measurable (cycles hBF hcont hnull F x hF hx a b f n) :=
  PairedIndependentMarks.block_measurable
    (leg_measurable hBF hcont hnull F x hF hx (target a b) f) n

theorem cycles_iIndepFun {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : CIRFeller.State →ᵇ ℝ) :
    iIndepFun (cycles hBF hcont hnull F x hF hx a b f) μ :=
  PairedIndependentMarks.block_iIndepFun
    (leg_measurable hBF hcont hnull F x hF hx (target a b) f)
    (legs_iIndepFun hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f)

theorem cycles_identDistrib {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    IdentDistrib (cycles hBF hcont hnull F x hF hx a b f (n + 1))
      (cycles hBF hcont hnull F x hF hx a b f 1) μ μ := by
  have hodd (k : ℕ) : IdentDistrib
      (leg hBF hcont hnull F x hF hx (target a b) f (2 * k + 1))
      (leg hBF hcont hnull F x hF hx (target a b) f 1) μ μ := by
    have h1 := leg_hasLaw hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f (2 * k)
    have h2 := leg_hasLaw hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f 0
    have he : canonicalMarkLaw F (target a b (2 * k)) hF (target_pos ha hab (2 * k))
        (target a b (2 * k + 1)) f =
      canonicalMarkLaw F (target a b 0) hF (target_pos ha hab 0) (target a b 1) f := by
      simp only [target_even, target_odd]
      rfl
    exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans (he.trans h2.map_eq.symm)⟩
  have heven (k : ℕ) : IdentDistrib
      (leg hBF hcont hnull F x hF hx (target a b) f (2 * k + 2))
      (leg hBF hcont hnull F x hF hx (target a b) f 2) μ μ := by
    have h1 := leg_hasLaw hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f (2 * k + 1)
    have h2 := leg_hasLaw hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f 1
    have he : canonicalMarkLaw F (target a b (2 * k + 1)) hF (target_pos ha hab (2 * k + 1))
        (target a b (2 * k + 1 + 1)) f =
      canonicalMarkLaw F (target a b 1) hF (target_pos ha hab 1) (target a b 2) f := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      simp only [target_even, target_odd]
      rfl
    exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans (he.trans h2.map_eq.symm)⟩
  exact PairedIndependentMarks.block_identDistrib
    (leg_measurable hBF hcont hnull F x hF hx (target a b) f)
    (legs_iIndepFun hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f) hodd heven n

theorem cycles_integrable {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : CIRFeller.State →ᵇ ℝ) (n : ℕ) :
    Integrable (cycles hBF hcont hnull F x hF hx a b f n) μ := by
  cases n with
  | zero =>
    exact leg_integrable hBF hcont hnull F x hF hx
      (target a b) (target_pos ha hab) f 0
  | succ n =>
    exact (leg_integrable hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f (2 * n + 1)).add
      (leg_integrable hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f (2 * n + 2))

private theorem greenMean_sum (hF : 1 < F) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ActualCIRHittingMean.greenMean F a b + ActualCIRHittingMean.greenMean F b a =
      CycleNumerator.duration F a b := by
  rw [ActualCIRHittingMean.greenMean, ite_eq_left hab.le,
    ActualCIRHittingMean.greenMean, ite_eq_right hab.not_ge]
  unfold GreenPoisson.upward GreenPoisson.downward CycleNumerator.duration
  rw [← intervalIntegral.integral_add (GreenPoisson.upwardDensity_intervalIntegrable hF ha (ha.trans hab))
    (GreenPoisson.downwardDensity_intervalIntegrable hF ha (ha.trans hab))]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp [GreenPoisson.upwardDensity, GreenPoisson.downwardDensity, GreenPoisson.flux]
  rw [← add_div]
  simp

theorem mean_length {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : CIRFeller.State →ᵇ ℝ) :
    (∫ ω, (cycles hBF hcont hnull F x hF hx a b f 1 ω).1 ∂μ) =
      CycleNumerator.duration F a b := by
  have hu := (leg_identDistrib_firstMark hBF hcont hnull F x hF hx
    (target a b) (target_pos ha hab) f 0).comp measurable_fst
  have hd := (leg_identDistrib_firstMark hBF hcont hnull F x hF hx
    (target a b) (target_pos ha hab) f 1).comp measurable_fst
  have hu' : (∫ ω, (leg hBF hcont hnull F x hF hx (target a b) f 1 ω).1 ∂μ) =
      ∫ ω, (CIRFirstHitMarks.firstMark hBF hcont hnull F a hF ha b f ω).1 ∂μ := hu.integral_eq
  have hd' : (∫ ω, (leg hBF hcont hnull F x hF hx (target a b) f 2 ω).1 ∂μ) =
      ∫ ω, (CIRFirstHitMarks.firstMark hBF hcont hnull F b hF (ha.trans hab) a f ω).1 ∂μ := hd.integral_eq
  change (∫ ω, (leg hBF hcont hnull F x hF hx (target a b) f 1 ω).1 +
    (leg hBF hcont hnull F x hF hx (target a b) f 2 ω).1 ∂μ) = _
  rw [integral_add
    (leg_integrable hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f 1).fst
    (leg_integrable hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f 2).fst,
    hu', hd',
    CIRFirstHitMarks.mean_length hBF hcont hnull F a hF ha b (ha.trans hab) f,
    CIRFirstHitMarks.mean_length hBF hcont hnull F b hF (ha.trans hab) a ha f]
  exact greenMean_sum F hF ha hab

theorem mean_reward {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : CIRFeller.State →ᵇ ℝ) :
    (∫ ω, (cycles hBF hcont hnull F x hF hx a b f 1 ω).2.1 ∂μ) =
      CycleNumerator.duration F a b * ∫ y, f y ∂CIRGammaState.law F := by
  have hu := (leg_identDistrib_firstMark hBF hcont hnull F x hF hx
    (target a b) (target_pos ha hab) f 0).comp measurable_snd.fst
  have hd := (leg_identDistrib_firstMark hBF hcont hnull F x hF hx
    (target a b) (target_pos ha hab) f 1).comp measurable_snd.fst
  have hu' : (∫ ω, (leg hBF hcont hnull F x hF hx (target a b) f 1 ω).2.1 ∂μ) =
      ∫ ω, (CIRFirstHitMarks.firstMark hBF hcont hnull F a hF ha b f ω).2.1 ∂μ := hu.integral_eq
  have hd' : (∫ ω, (leg hBF hcont hnull F x hF hx (target a b) f 2 ω).2.1 ∂μ) =
      ∫ ω, (CIRFirstHitMarks.firstMark hBF hcont hnull F b hF (ha.trans hab) a f ω).2.1 ∂μ := hd.integral_eq
  change (∫ ω, (leg hBF hcont hnull F x hF hx (target a b) f 1 ω).2.1 +
    (leg hBF hcont hnull F x hF hx (target a b) f 2 ω).2.1 ∂μ) = _
  rw [integral_add
    (leg_integrable hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f 1).snd.fst
    (leg_integrable hBF hcont hnull F x hF hx (target a b) (target_pos ha hab) f 2).snd.fst,
    hu', hd']
  change (∫ ω, (CIRFirstHitMarks.firstMark hBF hcont hnull F a hF ha b f ω).2.1 ∂μ) +
    (∫ ω, (CIRFirstHitMarks.firstMark hBF hcont hnull F b hF (ha.trans hab) a f ω).2.1 ∂μ) = _
  rw [CIRFirstHitMarks.mean_reward_upward hBF hcont hnull F a hF ha b hab.le f,
    CIRFirstHitMarks.mean_reward_downward hBF hcont hnull F b hF (ha.trans hab) a ha hab.le f]
  exact CIRGammaState.green_cycle_mean hF ha hab f

/-- The actual expected bounded-test occupation average converges to the
Gamma mean. All cycle laws, independence, finite moments, and remainder
bounds have been derived from the supplied Brownian/CIR model. -/
theorem expected_reward_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (f : CIRFeller.State →ᵇ ℝ) :
    (∀ T : ℝ, 0 ≤ T → Integrable
      (fun ω => CIRCycleOccupation.primitive (rate (S).process f) T.toNNReal ω) μ) ∧
      Tendsto (fun T : ℝ =>
        (∫ ω, CIRCycleOccupation.primitive (rate (S).process f) T.toNNReal ω ∂μ) / T)
        atTop (𝓝 (∫ y, f y ∂CIRGammaState.law F)) := by
  let X := cycles hBF hcont hnull F x hF hx a b f
  have he : X = RegenerativeOccupationBound.marks (rate (S).process f)
      (startTime (S).process a b) ‖f‖ := cycles_eq_marks hBF hcont hnull F x hF hx a b f
  have hDn : ∀ᵐ ω ∂μ, 0 ≤ IIDDelayedRenewalReward.entry X ω := by
    rw [he]
    exact ae_of_all _ fun ω => (startTime (S).process a b 0 ω).coe_nonneg
  have hLn : ∀ᵐ ω ∂μ, 0 ≤ IIDDelayedRenewalReward.length X 0 ω := by
    rw [he]
    filter_upwards [starts_monotone hBF hcont hnull F x hF hx ha hab] with ω hm
    exact sub_nonneg.mpr (show (startTime (S).process a b 0 ω : ℝ) ≤
      (startTime (S).process a b 1 ω : ℝ) by exact_mod_cast hm (show 0 ≤ 1 by omega))
  have hbound : ∀ᵐ ω ∂μ, |IIDDelayedRenewalReward.reward X 0 ω| ≤
      IIDDelayedRenewalReward.variation X 0 ω := by
    rw [he]
    filter_upwards [starts_monotone hBF hcont hnull F x hF hx ha hab] with ω hm
    exact CIRCycleOccupation.primitive_increment_bound
      (rate_continuous (S).continuous (S).positive f)
      (fun t ω => by simpa only [Real.norm_eq_abs, rate] using CIRGammaState.lift_norm_le f ((S).process t ω))
      (hm (show 0 ≤ 1 by omega)) ω
  have hmean : 0 < ∫ ω, IIDDelayedRenewalReward.length X 0 ω ∂μ := by
    change 0 < ∫ ω, (cycles hBF hcont hnull F x hF hx a b f 1 ω).1 ∂μ
    rw [mean_length hBF hcont hnull F x hF hx ha hab f]
    exact CycleNumerator.duration_pos hF ha hab
  have hR : IIDDelayedRenewalReward.PartialRewardBound X
      (fun T ω => CIRCycleOccupation.primitive (rate (S).process f) T.toNNReal ω) μ := by
    rw [he]
    exact RegenerativeOccupationBound.partialRewardBound
      (rate_adapted (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) f)
      (rate_continuous (S).continuous (S).positive f) (norm_nonneg f)
      (fun t ω => by simpa only [Real.norm_eq_abs, rate] using CIRGammaState.lift_norm_le f ((S).process t ω))
      (starts_unbounded hBF hcont hnull F x hF hx ha hab)
  have hh := IIDDelayedRenewalReward.expected_reward_tendsto
    (cycles_measurable hBF hcont hnull F x hF hx a b f)
    (cycles_iIndepFun hBF hcont hnull F x hF hx ha hab f)
    (cycles_identDistrib hBF hcont hnull F x hF hx ha hab f)
    (cycles_integrable hBF hcont hnull F x hF hx ha hab f 0).fst hDn
    (cycles_integrable hBF hcont hnull F x hF hx ha hab f 0).snd.snd
    (cycles_integrable hBF hcont hnull F x hF hx ha hab f 1).fst hLn hmean
    (cycles_integrable hBF hcont hnull F x hF hx ha hab f 1).snd.snd hbound hR
  refine ⟨hh.1, ?_⟩
  have hr : (∫ ω, IIDDelayedRenewalReward.reward X 0 ω ∂μ) /
      (∫ ω, IIDDelayedRenewalReward.length X 0 ω ∂μ) = ∫ y, f y ∂CIRGammaState.law F := by
    change (∫ ω, (cycles hBF hcont hnull F x hF hx a b f 1 ω).2.1 ∂μ) /
      (∫ ω, (cycles hBF hcont hnull F x hF hx a b f 1 ω).1 ∂μ) = _
    rw [mean_reward hBF hcont hnull F x hF hx ha hab f,
      mean_length hBF hcont hnull F x hF hx ha hab f]
    exact mul_div_cancel_left₀ _ (CycleNumerator.duration_pos hF ha hab).ne'
  dsimp only [X] at hr
  rw [hr] at hh
  exact hh.2

end ItoPort.CIRTwoPointCycles
