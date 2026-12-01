import ItoPort.CIRPathCycleChargedMarks
import ItoPort.RegenerativeVariationBound

/-! # Renewal reward for the actual finite-phase switching policy

The unfinished-cycle bound is proved using the literal absolute running
reward and the original charged intervention count. The rates are affine
and need not be bounded. All entry and cycle moments come from actual
Green occupation, while independence comes from stopping-time restart.
-/

noncomputable section
namespace ItoPort.CIRPathCycleRenewal
open Switching MeasureTheory ProbabilityTheory Set Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal BigOperators Fin.NatCast Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {k : ℕ} (entry : ℝ) (crossing : Fin k → ℝ) (eta : ℝ) (level : Fin (k + 1) → ℝ)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "offset" => PathCyclePolicy.initialOffset entry x
local notation "tau" => PathCyclePolicy.timesOffset
  (CIRConstructedProcess.Solution.process (ActualCIRControl.solution hBF hcont hnull F x hF hx))
  entry crossing (PathCyclePolicy.initialOffset entry x)
local notation "R" => CIRPathCycleMarks.regenerationTime hBF hcont hnull F x hF hx entry crossing
local notation "M" => CIRPathCycleMarks.marks hBF hcont hnull F x hF hx entry crossing eta level

def heldRate (t : ℝ≥0) (ω : Ω) : ℝ :=
  GeneratorIdentity.reward eta
    (level (PathCyclePolicy.processOffset (S).process entry crossing offset t ω)) ((S).process t ω)

def absoluteReward (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t, |heldRate hBF hcont hnull F x hF hx entry crossing eta level t ω| ∂timeMeasure_T T

def netReward (cost : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  CIRPathCycleMarks.heldReward hBF hcont hnull F x hF hx entry crossing eta level T ω -
    cost * SwitchingCount.count tau T ω

def cumulativeVariation (cost : ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  absoluteReward hBF hcont hnull F x hF hx entry crossing eta level T ω +
    |cost| * SwitchingCount.count tau T ω

theorem process_path_measurable (ω : Ω) :
    Measurable (fun t => PathCyclePolicy.processOffset (S).process entry crossing offset t ω) := by
  have hq : Measurable (Function.uncurry (PathCyclePolicy.processOffset (S).process entry crossing offset)) :=
    PathCyclePolicy.measurable_uncurry_process_offset entry crossing offset
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
  have hj : Measurable (fun t : ℝ≥0 => (t, ω)) := measurable_id.prodMk measurable_const
  have hc := hq.comp hj
  dsimp only [Function.comp_def, Function.uncurry] at hc
  exact hc

theorem heldRate_integrable (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => heldRate hBF hcont hnull F x hF hx entry crossing eta level t ω)
      (timeMeasure_T T) :=
  SequentialHoldingReward.integrable_selector
    (process_path_measurable hBF hcont hnull F x hF hx entry crossing ω)
    (fun i => CIRPathCycleMarks.reward_path_integrable hBF hcont hnull F x hF hx eta level i T ω)

theorem heldRate_measurable :
    Measurable (Function.uncurry (heldRate hBF hcont hnull F x hF hx entry crossing eta level)) := by
  have hp := PathCyclePolicy.measurable_uncurry_process_offset entry crossing offset
    (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
  have hl := (measurable_of_countable level).comp hp
  exact (hl.const_mul eta).sub (((hl.pow_const 2).mul (S).measurable).div_const 2)

theorem netReward_measurable (cost : ℝ) (T : ℝ≥0) :
    Measurable (netReward hBF hcont hnull F x hF hx entry crossing eta level cost T) := by
  have hi : StronglyMeasurable (fun ω => ∫ t,
      heldRate hBF hcont hnull F x hF hx entry crossing eta level t ω ∂timeMeasure_T T) :=
    (heldRate_measurable hBF hcont hnull F x hF hx entry crossing eta level).stronglyMeasurable.integral_prod_left
  have hc := SwitchingCount.measurable_count_of_stoppingTime tau 𝓕
    (fun n _ => PathCyclePolicy.isStoppingTime_offset entry crossing offset
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous n) T
  exact hi.measurable.sub (((measurable_of_countable ((↑) : ℕ → ℝ)).comp hc).const_mul cost)

/-- Actual cumulative absolute reward and intervention variation control
all finite-horizon increments, including a possible initial switch. -/
theorem variation_bounds (hk : 0 < k)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (cost : ℝ) (ω : Ω) :
    Monotone (fun T => cumulativeVariation hBF hcont hnull F x hF hx entry crossing eta level cost T ω) ∧
    (∀ T, |netReward hBF hcont hnull F x hF hx entry crossing eta level cost T ω| ≤
      cumulativeVariation hBF hcont hnull F x hF hx entry crossing eta level cost T ω) ∧
    (∀ s t, s ≤ t →
      |netReward hBF hcont hnull F x hF hx entry crossing eta level cost t ω -
        netReward hBF hcont hnull F x hF hx entry crossing eta level cost s ω| ≤
      cumulativeVariation hBF hcont hnull F x hF hx entry crossing eta level cost t ω -
        cumulativeVariation hBF hcont hnull F x hF hx entry crossing eta level cost s ω) := by
  let H := heldRate hBF hcont hnull F x hF hx entry crossing eta level
  let U := absoluteReward hBF hcont hnull F x hF hx entry crossing eta level
  let A := CIRPathCycleMarks.heldReward hBF hcont hnull F x hF hx entry crossing eta level
  let N (t : ℝ≥0) := (SwitchingCount.count tau t ω : ℝ)
  have hN : Monotone N := fun s t hst => Nat.cast_le.mpr
    (SwitchingCount.count_monotone
      (PathCyclePolicy.noAccumulation_offset hk entry crossing hentry hcross offset (S).continuous ω) hst)
  have hU (s t : ℝ≥0) (hst : s ≤ t) :
      U t ω - U s ω = ∫ r in Ioc s t, |H r ω| ∂timeMeasure :=
    FiniteSwitchingIto.primitive_sub hst le_rfl
      (heldRate_integrable hBF hcont hnull F x hF hx entry crossing eta level t ω).abs
  have hmonoU : Monotone (fun t => U t ω) := by
    intro s t hst
    have hn : 0 ≤ U t ω - U s ω := by
      rw [hU s t hst]
      exact integral_nonneg (fun _ => abs_nonneg _)
    linarith
  have hA (s t : ℝ≥0) (hst : s ≤ t) : |A t ω - A s ω| ≤ U t ω - U s ω := by
    rw [hU s t hst]
    have hi := FiniteSwitchingIto.primitive_sub hst le_rfl
      (heldRate_integrable hBF hcont hnull F x hF hx entry crossing eta level t ω)
    change A t ω - A s ω = _ at hi
    rw [hi]
    exact abs_integral_le_integral_abs
  refine ⟨?_, ?_, ?_⟩
  · intro s t hst
    exact add_le_add (hmonoU hst) (mul_le_mul_of_nonneg_left (hN hst) (abs_nonneg cost))
  · intro T
    change |A T ω - cost * N T| ≤ U T ω + |cost| * N T
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (show 0 ≤ N T from Nat.cast_nonneg _)]
    have hh : |A T ω| ≤ U T ω := abs_integral_le_integral_abs
    linarith
  · intro s t hst
    change |(A t ω - cost * N t) - (A s ω - cost * N s)| ≤
      (U t ω + |cost| * N t) - (U s ω + |cost| * N s)
    rw [show (A t ω - cost * N t) - (A s ω - cost * N s) =
      (A t ω - A s ω) - cost * (N t - N s) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hN hst))]
    nlinarith [hA s t hst]

/-- Literal absolute held reward obeys the same original holding partition. -/
theorem absolute_prefix (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n,
      absoluteReward hBF hcont hnull F x hF hx entry crossing eta level (R n ω) ω =
      ∑ j ∈ Finset.range ((k + 1) * n + 1),
        (CIRCycleOccupation.primitive
          (fun t ω => |GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω)|)
          ((tau (j + 1) ω).untopD 0) ω -
        CIRCycleOccupation.primitive
          (fun t ω => |GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω)|)
          ((tau j ω).untopD 0) ω) := by
  filter_upwards [CIRPathCycleMarks.regeneration_finite hBF hcont hnull F x hF hx entry crossing he hentry,
    CIRPathCycleMarks.count_at_regeneration hBF hcont hnull F x hF hx entry crossing hk he hentry hcross]
    with ω hf hc n
  have ht : tau ((k + 1) * n + 1) ω = (R n ω : WithTop ℝ≥0) := by
    cases ht' : tau ((k + 1) * n + 1) ω with
    | top => exact (hf n ht').elim
    | coe t => simp only [CIRPathCycleMarks.regenerationTime, ht', WithTop.untopD_coe]
  exact SequentialHoldingReward.integral_process_at_event
    (fun n (_ : Ω) => PathCyclePolicy.phase k (n + offset))
    (fun i t ω => |GeneratorIdentity.reward eta (level i) ((S).process t ω)|) rfl
    (PathCyclePolicy.timesOffset_mono entry crossing offset ω)
    (PathCyclePolicy.noAccumulation_offset hk entry crossing hentry hcross offset (S).continuous ω)
    _ _ ht (hc n) (process_path_measurable hBF hcont hnull F x hF hx entry crossing ω)
    (fun i => (CIRPathCycleMarks.reward_path_integrable hBF hcont hnull F x hF hx eta level i _ ω).abs)

theorem leg_variation_eq (j : ℕ) (ω : Ω) :
    (CIRIntegrableIndependentLegs.leg hBF hcont hnull F x hF hx
      (CIRPeriodicCycleMarks.targets (Nat.zero_lt_succ k) (CIRPathCycleMarks.cycleLevels entry crossing offset))
      (CIRPeriodicCycleMarks.sources (Nat.zero_lt_succ k) (CIRPathCycleMarks.entrySource eta level offset)
        (CIRPathCycleMarks.cycleSources eta level offset)) j ω).2.2 =
    CIRCycleOccupation.primitive
      (fun t ω => |GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω)|)
      ((tau (j + 1) ω).untopD 0) ω -
    CIRCycleOccupation.primitive
      (fun t ω => |GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω)|)
      ((tau j ω).untopD 0) ω := by
  simp only [CIRIntegrableIndependentLegs.leg, CIRIntegrableRegenerativeMarks.mark,
    CIRPathCycleMarks.targets_eq, CIRPathCycleMarks.sources_eq, CIRCycleOccupation.atStop_eq_integral]
  rfl

theorem cycle_absolute_identity (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n, (M (n + 1) ω).2.2 =
      absoluteReward hBF hcont hnull F x hF hx entry crossing eta level (R (n + 1) ω) ω -
        absoluteReward hBF hcont hnull F x hF hx entry crossing eta level (R n ω) ω := by
  filter_upwards [absolute_prefix hBF hcont hnull F x hF hx entry crossing eta level hk he hentry hcross]
    with ω hh n
  let A (j : ℕ) :=
    CIRCycleOccupation.primitive
      (fun t ω => |GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω)|)
      ((tau (j + 1) ω).untopD 0) ω -
    CIRCycleOccupation.primitive
      (fun t ω => |GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω)|)
      ((tau j ω).untopD 0) ω
  have hm : (M (n + 1) ω).2.2 = ∑ i : Fin (k + 1), A ((k + 1) * n + i.val + 1) := by
    simp only [CIRPathCycleMarks.marks, CIRPeriodicCycleMarks.cycles, BlockedIndependentMarks.block,
      Prod.snd_sum]
    exact Finset.sum_congr rfl (fun i _ => leg_variation_eq hBF hcont hnull F x hF hx entry crossing eta level _ ω)
  rw [hh (n + 1), hh n, hm]
  change (∑ i : Fin (k + 1), A ((k + 1) * n + i.val + 1)) =
    (∑ j ∈ Finset.range ((k + 1) * (n + 1) + 1), A j) -
      ∑ j ∈ Finset.range ((k + 1) * n + 1), A j
  rw [show (k + 1) * (n + 1) + 1 = ((k + 1) * n + 1) + (k + 1) by ring,
    Finset.sum_range_add, add_sub_cancel_left,
    Fin.sum_univ_eq_sum_range (fun i => A ((k + 1) * n + i + 1))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

/-- The actual regeneration clock escapes every deterministic horizon. -/
theorem starts_unbounded (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0, ∃ n, T < R n ω := by
  filter_upwards [CIRPathCycleMarks.regeneration_finite hBF hcont hnull F x hF hx entry crossing he hentry]
    with ω hf T
  have ht (n : ℕ) : (R n ω : WithTop ℝ≥0) = tau ((k + 1) * n + 1) ω := by
    cases hh : tau ((k + 1) * n + 1) ω with
    | top => exact (hf n hh).elim
    | coe t => simp only [CIRPathCycleMarks.regenerationTime, hh, WithTop.untopD_coe]
  obtain ⟨N, hN⟩ := PathCyclePolicy.noAccumulation_offset hk entry crossing hentry hcross offset (S).continuous ω T
  refine ⟨N + 1, ?_⟩
  apply WithTop.coe_lt_coe.mp
  rw [ht]
  exact hN ((k + 1) * (N + 1)) ((Nat.lt_succ_self N).trans_le
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ k))).le

variable (cost : ℝ)
local notation "Z" => CIRPathCycleChargedMarks.marks hBF hcont hnull F x hF hx entry crossing eta level cost
local notation "A" => netReward hBF hcont hnull F x hF hx entry crossing eta level cost
local notation "V" => cumulativeVariation hBF hcont hnull F x hF hx entry crossing eta level cost

/-- Both the clock and absolute charge variation agree with the actual
entry mark, even when the entry intervention occurs at time zero. -/
theorem entry_identities (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, (Z 0 ω).1 = (R 0 ω : ℝ) ∧ (Z 0 ω).2.2 = V (R 0 ω) ω := by
  filter_upwards [absolute_prefix hBF hcont hnull F x hF hx entry crossing eta level hk he hentry hcross,
    CIRPathCycleMarks.count_at_regeneration hBF hcont hnull F x hF hx entry crossing hk he hentry hcross]
    with ω hp hc
  have hv := leg_variation_eq hBF hcont hnull F x hF hx entry crossing eta level 0 ω
  have hp0 := hp 0
  simp only [mul_zero, zero_add, Finset.sum_range_one] at hp0
  simp only [zero_add] at hv
  have he : (M 0 ω).2.2 = absoluteReward hBF hcont hnull F x hF hx entry crossing eta level (R 0 ω) ω :=
    hv.trans hp0.symm
  constructor
  · simp only [CIRPathCycleChargedMarks.marks, CIRPathCycleChargedMarks.charge,
      CIRPathCycleMarks.marks, CIRPeriodicCycleMarks.cycles, BlockedIndependentMarks.block,
      CIRIntegrableIndependentLegs.leg, CIRIntegrableRegenerativeMarks.mark,
      CIRPathCycleMarks.targets_eq, StoppingTimeFiniteMean.realTime,
      CIRPathCycleMarks.regenerationTime, ThresholdHittingPolicy.times_zero,
      WithTop.untopD_coe, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
    rfl
  · change (M 0 ω).2.2 + |cost| = _
    rw [he, cumulativeVariation, hc 0]
    simp

/-- Full marked-cycle coordinates equal actual elapsed time, actual net
reward increment, and actual cumulative-variation increment. -/
theorem cycle_identities (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n,
      (Z (n + 1) ω).1 = (R (n + 1) ω : ℝ) - R n ω ∧
      (Z (n + 1) ω).2.1 = A (R (n + 1) ω) ω - A (R n ω) ω ∧
      (Z (n + 1) ω).2.2 = V (R (n + 1) ω) ω - V (R n ω) ω := by
  filter_upwards [cycle_absolute_identity hBF hcont hnull F x hF hx entry crossing eta level hk he hentry hcross,
    CIRPathCycleMarks.cycle_reward_identity hBF hcont hnull F x hF hx entry crossing eta level hk he hentry hcross,
    CIRPathCycleMarks.cycle_count hBF hcont hnull F x hF hx entry crossing hk he hentry hcross]
    with ω hv hr hc n
  refine ⟨?_, ?_, ?_⟩
  · have hd := CIRPeriodicCycleMarks.cycle_length_eq hBF hcont hnull F x hF hx
      (Nat.zero_lt_succ k) (CIRPathCycleMarks.cycleLevels entry crossing offset)
      (CIRPathCycleMarks.entrySource eta level offset) (CIRPathCycleMarks.cycleSources eta level offset) n ω
    simp only [CIRPathCycleMarks.targets_eq] at hd
    exact hd
  · change (M (n + 1) ω).2.1 - ((k : ℝ) + 1) * cost = _
    rw [hr n]
    dsimp only [netReward]
    nlinarith [congrArg (fun y : ℝ => cost * y) (hc n)]
  · change (M (n + 1) ω).2.2 + |((k : ℝ) + 1) * cost| = _
    rw [hv n, abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)]
    dsimp only [cumulativeVariation]
    nlinarith [congrArg (fun y : ℝ => |cost| * y) (hc n)]

/-- The unfinished-cycle condition is a consequence of literal holding
integrals, original intervention counts, and unbounded actual return times. -/
theorem partialRewardBound (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    IIDDelayedRenewalReward.PartialRewardBound Z (fun T ω => A T.toNNReal ω) μ := by
  have hv (ω : Ω) := variation_bounds hBF hcont hnull F x hF hx entry crossing eta level hk hentry hcross cost ω
  exact RegenerativeVariationBound.partialRewardBound
    (fun T => (netReward_measurable hBF hcont hnull F x hF hx entry crossing eta level cost T).aestronglyMeasurable)
    (entry_identities hBF hcont hnull F x hF hx entry crossing eta level cost hk he hentry hcross)
    (cycle_identities hBF hcont hnull F x hF hx entry crossing eta level cost hk he hentry hcross)
    (ae_of_all _ fun ω => (hv ω).1) (ae_of_all _ fun ω => (hv ω).2)
    (starts_unbounded hBF hcont hnull F x hF hx entry crossing hk he hentry hcross)

/-- Actual expected net reward of the named finite-phase policy converges
to the genuine cycle Green reward divided by its genuine cycle duration.
There is no iid, occupation-limit, or partial-cycle premise in this theorem. -/
theorem expected_netReward_tendsto (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    (∀ T : ℝ≥0, Integrable (A T) μ) ∧
      Tendsto (fun T : ℝ => (∫ ω, A T.toNNReal ω ∂μ) / T) atTop
        (𝓝 ((∫ ω, (Z 1 ω).2.1 ∂μ) / (∫ ω, (Z 1 ω).1 ∂μ))) := by
  obtain ⟨hm, hi, hd, hL⟩ := CIRPathCycleChargedMarks.marked_cycles hBF hcont hnull F x hF hx
    entry crossing eta level cost he hentry
  have hp n := CIRPathCycleChargedMarks.mark_properties hBF hcont hnull F x hF hx
    entry crossing eta level cost he hentry n
  have hlim := IIDDelayedRenewalReward.expected_reward_tendsto hm hi hd (hL 0).fst
    ((hp 0).mono fun _ h => h.1) (hL 0).snd.snd (hL 1).fst
    ((hp 1).mono fun _ h => h.1)
    (CIRPathCycleChargedMarks.mean_duration_pos hBF hcont hnull F x hF hx entry crossing eta level cost
      hk he hentry hcross) (hL 1).snd.snd ((hp 1).mono fun _ h => h.2)
    (partialRewardBound hBF hcont hnull F x hF hx entry crossing eta level cost hk he hentry hcross)
  refine ⟨fun T => ?_, hlim.2⟩
  simpa only [Real.toNNReal_coe] using hlim.1 (T : ℝ) T.coe_nonneg

/-- The renewal limit with all cycle expectations evaluated by the actual
one-sided Green occupation formulas. -/
theorem expected_netReward_green (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    Tendsto (fun T : ℝ => (∫ ω, A T.toNNReal ω ∂μ) / T) atTop
      (𝓝 (((∑ i : Fin (k + 1), CIRIntegrableFirstHitMarks.greenReward F
        (CIRPathCycleMarks.cycleLevels entry crossing offset i)
        (CIRPathCycleMarks.cycleLevels entry crossing offset
          (CIRPeriodicCycleMarks.slot (Nat.zero_lt_succ k) (i.val + 1)))
        (CIRPathCycleMarks.cycleSources eta level offset i)) - ((k : ℝ) + 1) * cost) /
      (∑ i : Fin (k + 1), ActualCIRHittingMean.greenMean F
        (CIRPathCycleMarks.cycleLevels entry crossing offset i)
        (CIRPathCycleMarks.cycleLevels entry crossing offset
          (CIRPeriodicCycleMarks.slot (Nat.zero_lt_succ k) (i.val + 1)))))) := by
  have h := (expected_netReward_tendsto hBF hcont hnull F x hF hx entry crossing eta level cost
    hk he hentry hcross).2
  have hd : (∫ ω, (Z 1 ω).1 ∂μ) =
      ∑ i : Fin (k + 1), ActualCIRHittingMean.greenMean F
        (CIRPathCycleMarks.cycleLevels entry crossing offset i)
        (CIRPathCycleMarks.cycleLevels entry crossing offset
          (CIRPeriodicCycleMarks.slot (Nat.zero_lt_succ k) (i.val + 1))) :=
    (CIRPathCycleMarks.cycle_means hBF hcont hnull F x hF hx entry crossing eta level he hentry).1
  rw [hd, CIRPathCycleChargedMarks.mean_reward hBF hcont hnull F x hF hx entry crossing eta level cost he hentry] at h
  exact h

end ItoPort.CIRPathCycleRenewal
