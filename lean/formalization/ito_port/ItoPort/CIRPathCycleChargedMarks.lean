import ItoPort.CIRPathCycleMarks

/-!
# Charged iid cycles of the actual ordered policy

Entry retains one actual intervention; every later complete cycle retains
all `k+1` interventions. Deterministic charges are applied to the actual
integrable occupation marks, and the literal held-label payoff is recovered
from the original policy's intervention counts.
-/

noncomputable section
namespace ItoPort.CIRPathCycleChargedMarks
open Switching MeasureTheory ProbabilityTheory Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal BigOperators Fin.NatCast

abbrev Mark := CIRIntegrableRegenerativeMarks.Mark

def charge (c : ℝ) (z : Mark) : Mark := (z.1, z.2.1 - c, z.2.2 + |c|)

theorem charge_measurable (c : ℝ) : Measurable (charge c) := by
  unfold charge
  fun_prop

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω))
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {k : ℕ} (entry : ℝ) (crossing : Fin k → ℝ) (eta : ℝ) (level : Fin (k + 1) → ℝ)
  (cost : ℝ)

local notation "S" => ActualCIRControl.solution hBF hcont hnull F x hF hx
local notation "M" => CIRPathCycleMarks.marks hBF hcont hnull F x hF hx entry crossing eta level
local notation "R" => CIRPathCycleMarks.regenerationTime hBF hcont hnull F x hF hx entry crossing

/-- The entry cost and all later cycle costs, with the original counting
convention preserved. -/
def marks (n : ℕ) (ω : Ω) : Mark :=
  charge (if n = 0 then cost else ((k : ℝ) + 1) * cost) (M n ω)

theorem marked_cycles (he : 0 < entry) (hentry : ∀ i, entry < crossing i) :
    (∀ n, Measurable (marks hBF hcont hnull F x hF hx entry crossing eta level cost n)) ∧
      iIndepFun (marks hBF hcont hnull F x hF hx entry crossing eta level cost) μ ∧
      (∀ n, IdentDistrib (marks hBF hcont hnull F x hF hx entry crossing eta level cost (n + 1))
        (marks hBF hcont hnull F x hF hx entry crossing eta level cost 1) μ μ) ∧
      (∀ n, Integrable (marks hBF hcont hnull F x hF hx entry crossing eta level cost n) μ) := by
  obtain ⟨hm, hi, hd, hL⟩ := CIRPathCycleMarks.marked_cycles hBF hcont hnull F x hF hx
    entry crossing eta level he hentry
  refine ⟨fun n => (charge_measurable _).comp (hm n), ?_, ?_, ?_⟩
  · exact hi.comp (fun n => charge (if n = 0 then cost else ((k : ℝ) + 1) * cost))
      (fun _ => charge_measurable _)
  · intro n
    change IdentDistrib
      (fun ω => charge (if n + 1 = 0 then cost else ((k : ℝ) + 1) * cost) (M (n + 1) ω))
      (fun ω => charge (if (1 : ℕ) = 0 then cost else ((k : ℝ) + 1) * cost) (M 1 ω)) μ μ
    simp only [Nat.add_one_ne_zero, one_ne_zero, ite_false]
    exact (hd n).comp (charge_measurable (((k : ℝ) + 1) * cost))
  · intro n
    exact (hL n).fst.prodMk (((hL n).snd.fst.sub (integrable_const _)).prodMk
      ((hL n).snd.snd.add (integrable_const _)))

/-- Charged variation remains a genuine integrable bound for net reward. -/
theorem mark_properties (he : 0 < entry) (hentry : ∀ i, entry < crossing i) (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ (marks hBF hcont hnull F x hF hx entry crossing eta level cost n ω).1 ∧
      |(marks hBF hcont hnull F x hF hx entry crossing eta level cost n ω).2.1| ≤
        (marks hBF hcont hnull F x hF hx entry crossing eta level cost n ω).2.2 := by
  have hp := CIRPeriodicCycleMarks.cycles_properties hBF hcont hnull F x hF hx
    (Nat.zero_lt_succ k)
    (CIRPathCycleMarks.cycleLevels entry crossing (PathCyclePolicy.initialOffset entry x))
    (CIRPathCycleMarks.entrySource eta level (PathCyclePolicy.initialOffset entry x))
    (CIRPathCycleMarks.cycleSources eta level (PathCyclePolicy.initialOffset entry x))
    (CIRPathCycleMarks.levels_positive crossing he hentry _)
    (CIRPathCycleMarks.reward_continuous _ _) (fun _ => CIRPathCycleMarks.reward_continuous _ _) n
  filter_upwards [hp] with ω hω
  refine ⟨hω.1, ?_⟩
  change |(M n ω).2.1 - (if n = 0 then cost else ((k : ℝ) + 1) * cost)| ≤
    (M n ω).2.2 + |if n = 0 then cost else ((k : ℝ) + 1) * cost|
  have hh := abs_sub (M n ω).2.1 (if n = 0 then cost else ((k : ℝ) + 1) * cost)
  have hb : |(M n ω).2.1| ≤ (M n ω).2.2 := hω.2
  linarith

/-- The charged entry mark is exactly the original running reward up to
the first regeneration, minus the first actual intervention cost. -/
theorem entry_payoff (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ,
      (marks hBF hcont hnull F x hF hx entry crossing eta level cost 0 ω).2.1 =
      CIRPathCycleMarks.heldReward hBF hcont hnull F x hF hx entry crossing eta level (R 0 ω) ω - cost := by
  filter_upwards [CIRPathCycleMarks.holding_prefix hBF hcont hnull F x hF hx entry crossing eta level
    hk he hentry hcross] with ω hh
  have heq := CIRPathCycleMarks.leg_reward_eq hBF hcont hnull F x hF hx entry crossing eta level 0 ω
  simp only [zero_add] at heq
  have hh0 := hh 0
  simp only [mul_zero, zero_add, Finset.sum_range_one] at hh0
  change (M 0 ω).2.1 - cost = _
  congr 1
  exact heq.trans hh0.symm

/-- Literal realized net reward on every complete cycle of the named
admissible policy is its integrable iid charged mark. -/
theorem named_policy_cycle_payoff (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    let p := PathCycleControl.policy hk S
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) entry crossing hentry hcross
    ∀ᵐ ω ∂μ, ∀ n,
      ((∫ t, GeneratorIdentity.reward eta (level (p.process t ω)) ((S).process t ω)
        ∂timeMeasure_T (R (n + 1) ω)) -
      (∫ t, GeneratorIdentity.reward eta (level (p.process t ω)) ((S).process t ω)
        ∂timeMeasure_T (R n ω))) -
      cost * ((SwitchingCount.count p.times (R (n + 1) ω) ω : ℝ) -
        (SwitchingCount.count p.times (R n ω) ω : ℝ)) =
      (marks hBF hcont hnull F x hF hx entry crossing eta level cost (n + 1) ω).2.1 := by
  simpa only [marks, Nat.add_one_ne_zero, ite_false, charge] using
    CIRPathCycleMarks.named_policy_cycle_payoff hBF hcont hnull F x hF hx entry crossing eta level
      hk he hentry hcross cost

/-- The genuine expected cycle reward is the actual occupation Green
sum, less exactly the `k+1` intervention charges. -/
theorem mean_reward (he : 0 < entry) (hentry : ∀ i, entry < crossing i) :
    (∫ ω, (marks hBF hcont hnull F x hF hx entry crossing eta level cost 1 ω).2.1 ∂μ) =
      (∑ i : Fin (k + 1), CIRIntegrableFirstHitMarks.greenReward F
        (CIRPathCycleMarks.cycleLevels entry crossing (PathCyclePolicy.initialOffset entry x) i)
        (CIRPathCycleMarks.cycleLevels entry crossing (PathCyclePolicy.initialOffset entry x)
          (CIRPeriodicCycleMarks.slot (Nat.zero_lt_succ k) (i.val + 1)))
        (CIRPathCycleMarks.cycleSources eta level (PathCyclePolicy.initialOffset entry x) i)) -
        ((k : ℝ) + 1) * cost := by
  have hi := (CIRPathCycleMarks.marked_cycles hBF hcont hnull F x hF hx entry crossing eta level
    he hentry).2.2.2 1
  change (∫ ω, (M 1 ω).2.1 - ((k : ℝ) + 1) * cost ∂μ) = _
  rw [integral_sub hi.snd.fst (integrable_const _), integral_const]
  simp only [probReal_univ, one_smul]
  rw [(CIRPathCycleMarks.cycle_means hBF hcont hnull F x hF hx entry crossing eta level he hentry).2]

/-- Adding the actual deterministic cycle charge preserves independence
from every event in the original stopped filtration at that cycle's start. -/
theorem cycle_indep_past (he : 0 < entry) (hentry : ∀ i, entry < crossing i) (n : ℕ) :
    Indep (PathCyclePolicy.isStoppingTime_offset entry crossing (PathCyclePolicy.initialOffset entry x)
      (ActualCIRControl.solution_adapted hBF hcont hnull F x hF hx) (S).continuous
      ((k + 1) * n + 1)).measurableSpace
      (MeasurableSpace.comap (marks hBF hcont hnull F x hF hx entry crossing eta level cost (n + 1))
        inferInstance) μ := by
  have hm : Measurable[MeasurableSpace.comap (M (n + 1)) inferInstance]
      (marks hBF hcont hnull F x hF hx entry crossing eta level cost (n + 1)) :=
    (charge_measurable _).comp (Measurable.of_comap_le le_rfl)
  apply (Indep_iff _ _ μ).2
  intro s t hs ht
  exact (Indep_iff _ _ μ).1
    (CIRPathCycleMarks.cycle_indep_past hBF hcont hnull F x hF hx entry crossing eta level he hentry n)
    s t hs (hm.comap_le _ ht)

/-- Ordered distinct thresholds force a genuine positive elapsed time
between the original entry and the first complete return. -/
theorem duration_pos_ae (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    ∀ᵐ ω ∂μ, 0 < (marks hBF hcont hnull F x hF hx entry crossing eta level cost 1 ω).1 := by
  let τ := PathCyclePolicy.timesOffset (S).process entry crossing (PathCyclePolicy.initialOffset entry x)
  filter_upwards [CIRPathCycleMarks.regeneration_finite hBF hcont hnull F x hF hx entry crossing he hentry]
    with ω hf
  have ht (n : ℕ) : τ ((k + 1) * n + 1) ω = (R n ω : WithTop ℝ≥0) := by
    cases hh : τ ((k + 1) * n + 1) ω with
    | top => exact (hf n hh).elim
    | coe t =>
      have hh' : PathCyclePolicy.timesOffset (S).process entry crossing (PathCyclePolicy.initialOffset entry x)
          ((k + 1) * n + 1) ω = (t : WithTop ℝ≥0) := hh
      simp only [CIRPathCycleMarks.regenerationTime, hh', WithTop.untopD_coe]
  have ht0 : τ 1 ω = (R 0 ω : WithTop ℝ≥0) := by simpa only [mul_zero, zero_add] using ht 0
  have hs := PathCyclePolicy.next_switch_gt_offset hk entry crossing hentry hcross
    (PathCyclePolicy.initialOffset entry x) (S).continuous ht0
  have hlt : (R 0 ω : WithTop ℝ≥0) < (R 1 ω : WithTop ℝ≥0) := by
    exact (hs.trans_le (PathCyclePolicy.timesOffset_mono entry crossing _ ω
      (show 2 ≤ (k + 1) * 1 + 1 by omega))).trans_eq (ht 1)
  have hd := CIRPeriodicCycleMarks.cycle_length_eq hBF hcont hnull F x hF hx
    (Nat.zero_lt_succ k)
    (CIRPathCycleMarks.cycleLevels entry crossing (PathCyclePolicy.initialOffset entry x))
    (CIRPathCycleMarks.entrySource eta level (PathCyclePolicy.initialOffset entry x))
    (CIRPathCycleMarks.cycleSources eta level (PathCyclePolicy.initialOffset entry x)) 0 ω
  simp only [CIRPathCycleMarks.targets_eq] at hd
  change (M 1 ω).1 = (R 1 ω : ℝ) - (R 0 ω : ℝ) at hd
  change 0 < (M 1 ω).1
  rw [hd]
  exact sub_pos.mpr (NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hlt))

/-- The genuine integrable cycle duration has strictly positive mean;
no renewal or positive-mean premise is needed for this actual policy. -/
theorem mean_duration_pos (hk : 0 < k) (he : 0 < entry)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    0 < ∫ ω, (marks hBF hcont hnull F x hF hx entry crossing eta level cost 1 ω).1 ∂μ := by
  have hp := duration_pos_ae hBF hcont hnull F x hF hx entry crossing eta level cost hk he hentry hcross
  have hn := hp.mono (fun _ h => h.le)
  have hi := ((marked_cycles hBF hcont hnull F x hF hx entry crossing eta level cost he hentry).2.2.2 1).fst
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq.symm
  obtain ⟨ω, hpos, hzero⟩ := (hp.and hz).exists
  change (marks hBF hcont hnull F x hF hx entry crossing eta level cost 1 ω).1 = 0 at hzero
  linarith

end ItoPort.CIRPathCycleChargedMarks
