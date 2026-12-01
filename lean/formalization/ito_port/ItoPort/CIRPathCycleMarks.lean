import ItoPort.CIRPeriodicCyclePast
import ItoPort.PathCycleControl
import ItoPort.SequentialHoldingReward

/-!
# Marked cycles of the actual ordered switching policy

The finite periodic targets and affine sources are identified with the named
PathCycleControl policy, including its prescribed initial rotation. Actual
regeneration counts retain the entry intervention. Held-label integrals are
split at those original intervention times, rather than replaced by an
abstract reward stream.
-/

noncomputable section
namespace ItoPort.CIRPathCycleMarks
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal BigOperators Fin.NatCast
open CIRPeriodicCycleMarks

private theorem phase_mod_add (k n offset : ℕ) :
    PathCyclePolicy.phase k (n % (k + 1) + offset) = PathCyclePolicy.phase k (n + offset) := by
  unfold PathCyclePolicy.phase
  congr 1
  simp only [Nat.cast_add]
  congr 1
  apply Fin.ext
  simp

/-- Target list in the actual policy's prescribed rotation. -/
def cycleLevels {k : ℕ} (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ)
    (i : Fin (k + 1)) : ℝ := PathCyclePolicy.targetOffset entry crossing offset i.val

def entrySource {k : ℕ} (eta : ℝ) (level : Fin (k + 1) → ℝ) (offset : ℕ) : ℝ → ℝ :=
  GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k offset))

def cycleSources {k : ℕ} (eta : ℝ) (level : Fin (k + 1) → ℝ) (offset : ℕ)
    (i : Fin (k + 1)) : ℝ → ℝ :=
  GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (i.val + 1 + offset)))

theorem targets_eq {k : ℕ} (entry : ℝ) (crossing : Fin k → ℝ) (offset : ℕ) :
    targets (Nat.zero_lt_succ k) (cycleLevels entry crossing offset) =
      PathCyclePolicy.targetOffset entry crossing offset := by
  funext n
  dsimp [targets, cycleLevels, slot, PathCyclePolicy.targetOffset, PathCyclePolicy.target]
  rw [phase_mod_add]

theorem sources_eq {k : ℕ} (eta : ℝ) (level : Fin (k + 1) → ℝ) (offset n : ℕ) :
    sources (Nat.zero_lt_succ k) (entrySource eta level offset) (cycleSources eta level offset) n =
      GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (n + offset))) := by
  cases n with
  | zero => simp only [sources, entrySource, zero_add]
  | succ n =>
    dsimp [sources, cycleSources, slot]
    rw [Nat.add_assoc, phase_mod_add, ← Nat.add_assoc]

theorem levels_positive {k : ℕ} {entry : ℝ} (crossing : Fin k → ℝ)
    (he : 0 < entry) (hentry : ∀ i, entry < crossing i) (offset : ℕ) :
    ∀ i, 0 < cycleLevels entry crossing offset i := by
  intro i
  have hs (j : Fin (k + 1)) : 0 < PathCycleOccupation.switchPoint entry crossing j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · exact he
    · exact he.trans (hentry j)
  change 0 < PathCycleOccupation.switchPoint entry crossing (PathCyclePolicy.phase k (i.val + offset))
  exact hs _

theorem reward_continuous (eta label : ℝ) : Continuous (GeneratorIdentity.reward eta label) := by
  unfold GeneratorIdentity.reward
  fun_prop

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
local notation "labels" => fun n (_ : Ω) => PathCyclePolicy.phase k (n + offset)

def marks : ℕ → Ω → CIRIntegrableRegenerativeMarks.Mark :=
  cycles hBF hcont hnull F x hF hx (Nat.zero_lt_succ k) (cycleLevels entry crossing offset)
    (entrySource eta level offset) (cycleSources eta level offset)

/-- The concrete cycle time uses the same actual policy indices. -/
def regenerationTime (n : ℕ) (ω : Ω) : ℝ≥0 := (tau ((k + 1) * n + 1) ω).untopD 0

/-- Joint iid, genuine moments, and the retained initial-entry mark for the
actual rotated threshold policy. -/
theorem marked_cycles (he : 0 < entry) (hentry : ∀ i, entry < crossing i) :
    (∀ n, Measurable (marks hBF hcont hnull F x hF hx entry crossing eta level n)) ∧
      iIndepFun (marks hBF hcont hnull F x hF hx entry crossing eta level) μ ∧
      (∀ n, IdentDistrib (marks hBF hcont hnull F x hF hx entry crossing eta level (n + 1))
        (marks hBF hcont hnull F x hF hx entry crossing eta level 1) μ μ) ∧
      (∀ n, Integrable (marks hBF hcont hnull F x hF hx entry crossing eta level n) μ) := by
  have h0 : Continuous (entrySource eta level offset) := reward_continuous _ _
  have hc : ∀ i, Continuous (cycleSources eta level offset i) := fun _ => reward_continuous _ _
  have hi0 : Integrable (entrySource eta level offset) (GammaMeasure.law F) :=
    GreenTruncatedMoments.reward_integrable hF _ _
  have hi : ∀ i, Integrable (cycleSources eta level offset i) (GammaMeasure.law F) :=
    fun _ => GreenTruncatedMoments.reward_integrable hF _ _
  exact ⟨cycles_measurable hBF hcont hnull F x hF hx _ _ _ _ h0 hc,
    cycles_iIndepFun hBF hcont hnull F x hF hx _ _ _ _ (levels_positive crossing he hentry offset) h0 hc,
    cycles_identDistrib hBF hcont hnull F x hF hx _ _ _ _ (levels_positive crossing he hentry offset) h0 hc,
    cycles_integrable hBF hcont hnull F x hF hx _ _ _ _ (levels_positive crossing he hentry offset) h0 hc hi0 hi⟩

/-- Actual regeneration hits are finite simultaneously, including entry. -/
theorem regeneration_finite (he : 0 < entry) (hentry : ∀ i, entry < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n, tau ((k + 1) * n + 1) ω ≠ ⊤ := by
  have hz : ∀ n, 0 < PathCyclePolicy.targetOffset entry crossing offset n := by
    rw [← targets_eq entry crossing offset]
    exact targets_positive _ (levels_positive crossing he hentry offset)
  filter_upwards [CIRRegenerativeTimes.times_all_finite hBF hcont hnull F x hF hx _ hz]
    with ω hh using fun n => hh ((k + 1) * n + 1)

/-- Exactly one entry switch and `k+1` switches per full cycle are counted
at the original policy's regeneration times. No time-zero switch is dropped. -/
theorem count_at_regeneration (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n, SwitchingCount.count tau
      (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω) ω = (k + 1) * n + 1 := by
  filter_upwards [regeneration_finite hBF hcont hnull F x hF hx entry crossing he hentry]
    with ω hh n
  have ht : tau ((k + 1) * n + 1) ω =
      (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω : WithTop ℝ≥0) := by
    cases ht' : tau ((k + 1) * n + 1) ω with
    | top => exact (hh n ht').elim
    | coe t => simp only [regenerationTime, ht', WithTop.untopD_coe]
  exact PathCyclePolicy.count_at_switch_offset hk entry crossing hentry hcross offset (S).continuous ht

/-- Every complete cycle has exactly `k+1` actual interventions, with the
same closed-horizon counting convention as the original control objective. -/
theorem cycle_count (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n,
      (SwitchingCount.count tau (regenerationTime hBF hcont hnull F x hF hx entry crossing (n + 1) ω) ω : ℝ) -
      (SwitchingCount.count tau (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω) ω : ℝ) =
        (k : ℝ) + 1 := by
  filter_upwards [count_at_regeneration hBF hcont hnull F x hF hx entry crossing hk he hentry hcross]
    with ω hh n
  rw [hh (n + 1), hh n]
  push_cast
  ring

/-- Actual pathwise affine rewards are integrable on each finite horizon. -/
theorem reward_path_integrable (i : Fin (k + 1)) (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => GeneratorIdentity.reward eta (level i) ((S).process t ω)) (timeMeasure_T T) :=
  ((reward_continuous eta (level i)).comp ((S).continuous ω)).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

set_option maxHeartbeats 800000 in
/-- The held-label reward up to each regeneration endpoint is exactly its
indexed primitive sum on the original policy, not a surrogate reward stream. -/
theorem holding_prefix (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n,
      (∫ t, GeneratorIdentity.reward eta
        (level (PathCyclePolicy.processOffset (S).process entry crossing offset t ω)) ((S).process t ω)
        ∂timeMeasure_T (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω)) =
      ∑ j ∈ Finset.range ((k + 1) * n + 1),
        (CIRCycleOccupation.primitive
          (fun t ω => GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω))
          ((tau (j + 1) ω).untopD 0) ω -
        CIRCycleOccupation.primitive
          (fun t ω => GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω))
          ((tau j ω).untopD 0) ω) := by
  filter_upwards [regeneration_finite hBF hcont hnull F x hF hx entry crossing he hentry,
    count_at_regeneration hBF hcont hnull F x hF hx entry crossing hk he hentry hcross] with ω hfinite hcount n
  have ht : tau ((k + 1) * n + 1) ω =
      (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω : WithTop ℝ≥0) := by
    cases ht' : tau ((k + 1) * n + 1) ω with
    | top => exact (hfinite n ht').elim
    | coe t => simp only [regenerationTime, ht', WithTop.untopD_coe]
  have hp : Measurable (fun t => SwitchingLabel.process tau labels t ω) := by
    change Measurable (fun t => PathCyclePolicy.processOffset (S).process entry crossing offset t ω)
    have hq : Measurable (Function.uncurry (PathCyclePolicy.processOffset (S).process entry crossing offset)) :=
      PathCyclePolicy.measurable_uncurry_process_offset entry crossing offset
        (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
    have hj : Measurable (fun t : ℝ≥0 => (t, ω)) := measurable_id.prodMk measurable_const
    have hc := hq.comp hj
    dsimp only [Function.comp_def, Function.uncurry] at hc
    exact hc
  exact SequentialHoldingReward.integral_process_at_event labels
    (fun i t ω => GeneratorIdentity.reward eta (level i) ((S).process t ω)) rfl
    (PathCyclePolicy.timesOffset_mono entry crossing offset ω)
    (PathCyclePolicy.noAccumulation_offset hk entry crossing hentry hcross offset (S).continuous ω)
    _ _ ht (hcount n) hp (fun i => reward_path_integrable hBF hcont hnull F x hF hx eta level i _ ω)

/-- Literal accumulated running reward of the actual held-label process. -/
def heldReward (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t, GeneratorIdentity.reward eta
    (level (PathCyclePolicy.processOffset (S).process entry crossing offset t ω)) ((S).process t ω)
    ∂timeMeasure_T T

/-- The periodic source at every original leg is exactly the label held
on that intervention interval. -/
theorem leg_reward_eq (j : ℕ) (ω : Ω) :
    (CIRIntegrableIndependentLegs.leg hBF hcont hnull F x hF hx
      (targets (Nat.zero_lt_succ k) (cycleLevels entry crossing offset))
      (sources (Nat.zero_lt_succ k) (entrySource eta level offset) (cycleSources eta level offset)) j ω).2.1 =
    CIRCycleOccupation.primitive
      (fun t ω => GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω))
      ((tau (j + 1) ω).untopD 0) ω -
    CIRCycleOccupation.primitive
      (fun t ω => GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω))
      ((tau j ω).untopD 0) ω := by
  simp only [CIRIntegrableIndependentLegs.leg, CIRIntegrableRegenerativeMarks.mark,
    targets_eq, sources_eq, CIRCycleOccupation.atStop_eq_integral]
  rfl

/-- Every complete marked cycle is the actual held-label reward between
its two original regeneration times. -/
theorem cycle_reward_identity (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, ∀ n,
      (marks hBF hcont hnull F x hF hx entry crossing eta level (n + 1) ω).2.1 =
      heldReward hBF hcont hnull F x hF hx entry crossing eta level
        (regenerationTime hBF hcont hnull F x hF hx entry crossing (n + 1) ω) ω -
      heldReward hBF hcont hnull F x hF hx entry crossing eta level
        (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω) ω := by
  filter_upwards [holding_prefix hBF hcont hnull F x hF hx entry crossing eta level
    hk he hentry hcross] with ω hh n
  let A (j : ℕ) :=
    CIRCycleOccupation.primitive
      (fun t ω => GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω))
      ((tau (j + 1) ω).untopD 0) ω -
    CIRCycleOccupation.primitive
      (fun t ω => GeneratorIdentity.reward eta (level (PathCyclePolicy.phase k (j + offset))) ((S).process t ω))
      ((tau j ω).untopD 0) ω
  have hm : (marks hBF hcont hnull F x hF hx entry crossing eta level (n + 1) ω).2.1 =
      ∑ i : Fin (k + 1), A ((k + 1) * n + i.val + 1) := by
    simp only [marks, cycles, BlockedIndependentMarks.block, Prod.snd_sum, Prod.fst_sum]
    exact Finset.sum_congr rfl (fun i _ => leg_reward_eq hBF hcont hnull F x hF hx entry crossing eta level _ ω)
  rw [heldReward, heldReward, hh (n + 1), hh n, hm]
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

/-- Actual intervention costs are charged to the same cycle as the
corresponding closed-horizon count difference. -/
theorem cycle_payoff_identity (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) (cost : ℝ) :
    ∀ᵐ ω ∂μ, ∀ n,
      heldReward hBF hcont hnull F x hF hx entry crossing eta level
        (regenerationTime hBF hcont hnull F x hF hx entry crossing (n + 1) ω) ω -
      heldReward hBF hcont hnull F x hF hx entry crossing eta level
        (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω) ω -
      cost * ((SwitchingCount.count tau
        (regenerationTime hBF hcont hnull F x hF hx entry crossing (n + 1) ω) ω : ℝ) -
        (SwitchingCount.count tau
          (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω) ω : ℝ)) =
      (marks hBF hcont hnull F x hF hx entry crossing eta level (n + 1) ω).2.1 -
        ((k : ℝ) + 1) * cost := by
  filter_upwards [cycle_reward_identity hBF hcont hnull F x hF hx entry crossing eta level hk he hentry hcross,
    cycle_count hBF hcont hnull F x hF hx entry crossing hk he hentry hcross] with ω hr hc n
  rw [hc n, ← hr n, mul_comm cost]

/-- The cycle is independent of the entire original stopped filtration
at its actual entry, not merely independent of the previous cycle marks. -/
theorem cycle_indep_past (he : 0 < entry) (hentry : ∀ i, entry < crossing i) (n : ℕ) :
    Indep (PathCyclePolicy.isStoppingTime_offset entry crossing offset
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
      ((k + 1) * n + 1)).measurableSpace
      (MeasurableSpace.comap (marks hBF hcont hnull F x hF hx entry crossing eta level (n + 1))
        inferInstance) μ := by
  have h := CIRPeriodicCyclePast.cycle_indep_past hBF hcont hnull F x hF hx
    (Nat.zero_lt_succ k) (cycleLevels entry crossing offset) (entrySource eta level offset)
    (cycleSources eta level offset) (levels_positive crossing he hentry offset)
    (reward_continuous _ _) (fun _ => reward_continuous _ _) n
  simp only [targets_eq] at h
  exact h

/-- Genuine cycle means are the finite Green sums of the actual affine
holding sources in their prescribed rotation. -/
theorem cycle_means (he : 0 < entry) (hentry : ∀ i, entry < crossing i) :
    (∫ ω, (marks hBF hcont hnull F x hF hx entry crossing eta level 1 ω).1 ∂μ) =
      ∑ i : Fin (k + 1), ActualCIRHittingMean.greenMean F
        (cycleLevels entry crossing offset i)
        (cycleLevels entry crossing offset (slot (Nat.zero_lt_succ k) (i.val + 1))) ∧
    (∫ ω, (marks hBF hcont hnull F x hF hx entry crossing eta level 1 ω).2.1 ∂μ) =
      ∑ i : Fin (k + 1), CIRIntegrableFirstHitMarks.greenReward F
        (cycleLevels entry crossing offset i)
        (cycleLevels entry crossing offset (slot (Nat.zero_lt_succ k) (i.val + 1)))
        (cycleSources eta level offset i) := by
  have h := CIRPeriodicCycleMarks.cycle_means hBF hcont hnull F x hF hx
    (Nat.zero_lt_succ k) (cycleLevels entry crossing offset) (entrySource eta level offset)
    (cycleSources eta level offset) (levels_positive crossing he hentry offset)
    (reward_continuous _ _) (fun _ => reward_continuous _ _)
    (GreenTruncatedMoments.reward_integrable hF _ _)
    (fun _ => GreenTruncatedMoments.reward_integrable hF _ _)
  exact ⟨h.1, h.2.1⟩

/-- The literal admissible policy and its original full-horizon count
realize the charged cycle rewards, for either prescribed initial rotation. -/
theorem named_policy_cycle_payoff (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) (cost : ℝ) :
    let p := PathCycleControl.policy hk S
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) entry crossing hentry hcross
    ∀ᵐ ω ∂μ, ∀ n,
      ((∫ t, GeneratorIdentity.reward eta (level (p.process t ω)) ((S).process t ω)
        ∂timeMeasure_T (regenerationTime hBF hcont hnull F x hF hx entry crossing (n + 1) ω)) -
      (∫ t, GeneratorIdentity.reward eta (level (p.process t ω)) ((S).process t ω)
        ∂timeMeasure_T (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω))) -
      cost * ((SwitchingCount.count p.times
        (regenerationTime hBF hcont hnull F x hF hx entry crossing (n + 1) ω) ω : ℝ) -
        (SwitchingCount.count p.times
          (regenerationTime hBF hcont hnull F x hF hx entry crossing n ω) ω : ℝ)) =
      (marks hBF hcont hnull F x hF hx entry crossing eta level (n + 1) ω).2.1 -
        ((k : ℝ) + 1) * cost :=
  cycle_payoff_identity hBF hcont hnull F x hF hx entry crossing eta level hk he hentry hcross cost

end ItoPort.CIRPathCycleMarks
