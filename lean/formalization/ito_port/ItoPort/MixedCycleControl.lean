import ItoPort.MixedCycleCosts
import ItoPort.PathCycleControl
import ItoPort.ControlCountRate
import ItoPort.PolicyInitializationGain

/-!
# Actual mixed-cost cycle payoffs by a finite-phase potential

The marked cost is the literal lambda + rho * |new-old| at every counted
intervention. On the reverse cyclic phase graph it differs from a constant
charge by an exact potential increment. The finite-prefix discrepancy is
therefore a terminal label term, not a renewal approximation. All count and
payoff integrability used below comes from the constructed CIR policy.
No arbitrary-policy mixed-cost upper bound is asserted.
-/

noncomputable section
namespace ItoPort.MixedCycleControl
open Switching MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal
open MixedCycleCosts

/-- Mean charge per intervention in one complete marked cycle. -/
def effectiveCost {k : ℕ} (flat proportional : ℝ) (level : Fin (k + 1) → ℝ) : ℝ :=
  flat + 2 * proportional * (level (Fin.last k) - level 0) / ((k : ℝ) + 1)

/-- A concrete potential on the actual reverse cyclic phase graph. -/
def potential {k : ℕ} (proportional : ℝ) (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : ℝ :=
  2 * proportional * (level (Fin.last k) - level 0) / ((k : ℝ) + 1) * (i : ℕ) -
    proportional * (level i - level 0)

/-- Each literal mixed charge equals its mean plus a potential increment. -/
theorem intervention_eq_potential {k : ℕ} (flat proportional : ℝ)
    {level : Fin (k + 1) → ℝ} (hlevel : Monotone level) (i : Fin (k + 1)) :
    intervention flat proportional (level i) (level (PathCycleOccupation.destination i)) =
      effectiveCost flat proportional level + potential proportional level (PathCycleOccupation.destination i) -
        potential proportional level i := by
  refine Fin.cases ?_ (fun r => ?_) i
  · have hspan := sub_nonneg.mpr (hlevel (Fin.zero_le (Fin.last k)))
    simp only [PathCycleOccupation.destination_zero, intervention, abs_of_nonneg hspan,
      potential, effectiveCost, Fin.val_zero, Nat.cast_zero, Fin.val_last, sub_self, mul_zero, sub_zero]
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
    ring
  · have hgap := hlevel (show r.castSucc ≤ r.succ by change r.val ≤ r.val + 1; omega)
    simp only [PathCycleOccupation.destination_succ, intervention,
      abs_of_nonpos (sub_nonpos.mpr hgap), potential, effectiveCost,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

theorem effectiveCost_cycleCost {k : ℕ} (flat proportional : ℝ)
    {level : Fin (k + 1) → ℝ} (hlevel : Monotone level) :
    ((k : ℝ) + 1) * effectiveCost flat proportional level = cycleCost flat proportional level := by
  rw [cycleCost_eq flat proportional hlevel, effectiveCost]
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]

/-- Exact identification with the already constructed analytic cycle numerator. -/
theorem effective_numerator {k : ℕ} (F eta flat proportional : ℝ)
    {level : Fin (k + 1) → ℝ} (hlevel : Monotone level) (crossing : Fin k → ℝ) (entry : ℝ) :
    CycleNumerator.numerator F eta (effectiveCost flat proportional level)
      (fun r : Fin k => level r.castSucc) (fun r => level r.succ) crossing entry =
        MixedCycleCosts.numerator F eta flat proportional level crossing entry := by
  simp only [CycleNumerator.numerator, MixedCycleCosts.numerator, Fintype.card_fin,
    effectiveCost_cycleCost flat proportional hlevel]

section Policies
variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MeasurableSpace Label] {𝓕 : Filtration ℝ≥0 mΩ} {initial : Label}

/-- Actual indexed mixed intervention cost, including every time-zero switch. -/
def charge (level : Label → ℝ) (flat proportional : ℝ)
    (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial) (T : ℝ≥0) (ω : Ω) : ℝ :=
  SwitchingCount.jumpSum p.times
    (fun n ω => intervention flat proportional (level (p.labels (n - 1) ω)) (level (p.labels n ω))) T ω

/-- The exact finite-prefix identity on an admissible policy satisfying the
literal edge potential law. This law is proved for the actual cycle below. -/
theorem charge_eq_of_potential (level : Label → ℝ) (flat proportional mean : ℝ)
    (pot : Label → ℝ) (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hmark : ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n →
      intervention flat proportional (level (p.labels (n - 1) ω)) (level (p.labels n ω)) =
        mean + pot (p.labels n ω) - pot (p.labels (n - 1) ω)) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      charge level flat proportional p T ω = mean * (SwitchingCount.count p.times T ω : ℝ) +
        pot (p.process T ω) - pot initial := by
  filter_upwards [p.ordered, p.no_accumulation, hmark] with ω ho hn hm T
  have hfinite := (SwitchingCount.noAccumulation_iff_finite_indices p.times ω).1 hn T
  have he : charge level flat proportional p T ω =
      SwitchingCount.jumpSum p.times (fun _ _ => mean) T ω +
        SwitchingCount.jumpSum p.times (fun n ω => pot (p.labels n ω) - pot (p.labels (n - 1) ω)) T ω := by
    unfold charge SwitchingCount.jumpSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hmem
    have hh := hm n ((SwitchingCount.mem_events hfinite n).1 hmem).1
    linarith
  rw [he, SwitchingCount.jumpSum_const, SwitchingCount.jumpSum_telescope ho hn]
  change mean * (SwitchingCount.count p.times T ω : ℝ) +
    (pot (p.process T ω) - pot (p.labels 0 ω)) = _
  rw [p.initial_label ω]
  ring

variable [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)

/-- Real expected marked payoff; every use of its limit below also proves
the integrability of the literal net payoff. -/
def payoff (level : Label → ℝ) (eta flat proportional : ℝ) (T : ℝ≥0) : ℝ :=
  ∫ ω, SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω -
    charge level flat proportional p T ω ∂μ

/-- The liminf of genuine expected marked payoffs. Its actual uses below
include explicit integrability and an ordinary finite average limit. -/
def gain (level : Label → ℝ) (eta flat proportional : ℝ) : EReal :=
  liminf (fun t : ℝ => ((payoff S p level eta flat proportional t.toNNReal / t : ℝ) : EReal)) atTop

theorem selected_potential_integrable (pot : Label → ℝ) (T : ℝ≥0) :
    Integrable (fun ω => pot (p.process T ω)) μ := by
  classical
  have hm : Measurable (fun ω => pot (p.process T ω)) :=
    (measurable_of_finite pot).comp (p.process_measurable.comp measurable_prodMk_left)
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ i : Label, |pot i|)
  apply Eventually.of_forall
  intro ω
  simpa only [Real.norm_eq_abs] using
    (Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset Label)) => abs_nonneg (pot i))
      (Finset.mem_univ (p.process T ω)))

theorem charge_integrable_of_potential (level : Label → ℝ) (flat proportional mean : ℝ)
    (pot : Label → ℝ)
    (hcharge : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      charge level flat proportional p T ω = mean * (SwitchingCount.count p.times T ω : ℝ) +
        pot (p.process T ω) - pot initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) (T : ℝ≥0) :
    Integrable (charge level flat proportional p T) μ := by
  apply ((((hN T).const_mul mean).add (selected_potential_integrable p pot T)).sub
    (integrable_const (pot initial))).congr
  filter_upwards [hcharge] with ω hω
  exact (hω T).symm

theorem payoff_eq_of_potential (level : Label → ℝ) (eta flat proportional mean : ℝ)
    (pot : Label → ℝ)
    (hcharge : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      charge level flat proportional p T ω = mean * (SwitchingCount.count p.times T ω : ℝ) +
        pot (p.process T ω) - pot initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) (T : ℝ≥0) :
    payoff S p level eta flat proportional T =
      ControlCountRate.payoff S p level (fun _ => 0) eta mean T +
        pot initial - ∫ ω, pot (p.process T ω) ∂μ := by
  have hR := SwitchingRewardIntegrability.runningReward_integrable level (fun _ => 0) eta
    p.process_measurable (S).measurable T ((S).integrable_prod T)
  have hpot := selected_potential_integrable p pot T
  unfold payoff ControlCountRate.payoff
  rw [integral_congr_ae (hcharge.mono (fun ω hω => congrArg
    (fun z => SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta
      p.process (S).process T ω - z) (hω T)))]
  have he : (fun ω => SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta
      p.process (S).process T ω - (mean * (SwitchingCount.count p.times T ω : ℝ) +
        pot (p.process T ω) - pot initial)) =
      fun ω => (SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta
        p.process (S).process T ω - mean * (SwitchingCount.count p.times T ω : ℝ)) +
        pot initial - pot (p.process T ω) := by funext ω; ring
  rw [he]
  rw [integral_sub (f := fun ω =>
      SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω -
        mean * (SwitchingCount.count p.times T ω : ℝ) + pot initial)
      ((hR.sub ((hN T).const_mul mean)).add (integrable_const _)) hpot]
  rw [integral_add (f := fun ω =>
      SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω -
        mean * (SwitchingCount.count p.times T ω : ℝ))
      (hR.sub ((hN T).const_mul mean)) (integrable_const _), integral_const]
  simp

/-- The bounded label potential contributes zero in expected time average. -/
theorem payoff_average_of_potential (level : Label → ℝ) (eta flat proportional mean : ℝ)
    (pot : Label → ℝ)
    (hcharge : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      charge level flat proportional p T ω = mean * (SwitchingCount.count p.times T ω : ℝ) +
        pot (p.process T ω) - pot initial)
    (hN : ∀ T, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    {g : ℝ} (havg : Tendsto (fun t : ℝ =>
      ControlCountRate.payoff S p level (fun _ => 0) eta mean t.toNNReal / t) atTop (𝓝 g)) :
    Tendsto (fun t : ℝ => payoff S p level eta flat proportional t.toNNReal / t) atTop (𝓝 g) := by
  have hb := CalibratedPolicyGain.bias_boundary_tendsto_zero S p (fun i _ => pot i)
    (fun _ => measurable_const) (fun _ _ _ => differentiableAt_const _)
    (fun _ => ⟨0, le_rfl, fun _ _ => by simp⟩)
  have hh := havg.add hb
  simp only [add_zero] at hh
  apply hh.congr
  intro t
  rw [payoff_eq_of_potential S p level eta flat proportional mean pot hcharge hN]
  ring

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
private theorem prependOne_labels_succ (i : Label) (hi : initial ≠ i) (n : ℕ) (ω : Ω) :
    (PolicyInitialization.prependOne p i hi).labels (n + 1) ω = p.labels n ω := by
  cases n with
  | zero => simp [PolicyInitialization.prependOne, PolicyInitialization.prepend,
      PolicyInitialization.prependLabels, p.initial_label ω]
  | succ n => simp [PolicyInitialization.prependOne, PolicyInitialization.prepend,
      PolicyInitialization.prependLabels, show ¬ n + 1 + 1 ≤ 1 by omega]

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
private theorem prefix_charge_prependOne (level : Label → ℝ) (flat proportional : ℝ)
    (i : Label) (hi : initial ≠ i) (N : ℕ) (ω : Ω) :
    (∑ n ∈ Finset.Ioc 0 (N + 1), intervention flat proportional
      (level ((PolicyInitialization.prependOne p i hi).labels (n - 1) ω))
      (level ((PolicyInitialization.prependOne p i hi).labels n ω))) =
        intervention flat proportional (level i) (level initial) +
          ∑ n ∈ Finset.Ioc 0 N, intervention flat proportional
            (level (p.labels (n - 1) ω)) (level (p.labels n ω)) := by
  induction N with
  | zero =>
    simp [prependOne_labels_succ, (PolicyInitialization.prependOne p i hi).initial_label ω,
      p.initial_label ω]
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih, Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    simp only [Nat.add_sub_cancel, prependOne_labels_succ]
    ring

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
/-- The charged initialization mark is retained exactly, including when
original cycle interventions also occur at time zero. -/
theorem charge_prependOne (level : Label → ℝ) (flat proportional : ℝ)
    (i : Label) (hi : initial ≠ i) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      charge level flat proportional (PolicyInitialization.prependOne p i hi) T ω =
        intervention flat proportional (level i) (level initial) + charge level flat proportional p T ω := by
  let q := PolicyInitialization.prependOne p i hi
  have hcount : ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingCount.count q.times T ω = 1 + SwitchingCount.count p.times T ω :=
    PolicyInitialization.prepend_count p 1 (fun n => if n = 0 then i else initial)
      (show (if (0 : ℕ) = 0 then i else initial) = i by simp) (by simp) (by
        intro n hn
        obtain rfl : n = 0 := by omega
        simpa using hi)
  filter_upwards [q.ordered, q.no_accumulation, p.ordered, p.no_accumulation, hcount]
    with ω hqo hqn hpo hpn hc T
  unfold charge
  rw [SwitchingCount.jumpSum_eq_prefix hqo hqn, hc T,
    show 1 + SwitchingCount.count p.times T ω = SwitchingCount.count p.times T ω + 1 by omega]
  rw [prefix_charge_prependOne p level flat proportional i hi]
  rw [SwitchingCount.jumpSum_eq_prefix hpo hpn]

omit [Fintype Label] [MeasurableSingletonClass Label] in
private theorem runningReward_prependOne (level : Label → ℝ) (eta : ℝ)
    (i : Label) (hi : initial ≠ i) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta
        (PolicyInitialization.prependOne p i hi).process (S).process T ω =
      SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω := by
  have hp := PolicyInitialization.prepend_process p 1 (fun n => if n = 0 then i else initial)
    (show (if (0 : ℕ) = 0 then i else initial) = i by simp) (by simp) (by
        intro n hn
        obtain rfl : n = 0 := by omega
        simpa using hi)
  filter_upwards [hp] with ω hω T
  unfold SwitchingRewardIntegrability.runningReward
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  have ht : (PolicyInitialization.prependOne p i hi).process t ω = p.process t ω := hω t
  simp only [SwitchingRewardIntegrability.rewardRate, ht]

omit [Fintype Label] [MeasurableSingletonClass Label] in
theorem net_integrable_prependOne (level : Label → ℝ) (eta flat proportional : ℝ)
    (hnet : ∀ T, Integrable (fun ω => SwitchingRewardIntegrability.runningReward level (fun _ => 0)
      eta p.process (S).process T ω - charge level flat proportional p T ω) μ)
    (i : Label) (hi : initial ≠ i) (T : ℝ≥0) :
    Integrable (fun ω => SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta
      (PolicyInitialization.prependOne p i hi).process (S).process T ω -
      charge level flat proportional (PolicyInitialization.prependOne p i hi) T ω) μ := by
  apply ((hnet T).sub (integrable_const (intervention flat proportional (level i) (level initial)))).congr
  filter_upwards [runningReward_prependOne S p level eta i hi, charge_prependOne p level flat proportional i hi]
    with ω hr hc
  rw [hr T, hc T]
  dsimp only [Pi.sub_apply]
  ring

omit [Fintype Label] [MeasurableSingletonClass Label] in
theorem payoff_prependOne (level : Label → ℝ) (eta flat proportional : ℝ)
    (hnet : ∀ T, Integrable (fun ω => SwitchingRewardIntegrability.runningReward level (fun _ => 0)
      eta p.process (S).process T ω - charge level flat proportional p T ω) μ)
    (i : Label) (hi : initial ≠ i) (T : ℝ≥0) :
    payoff S (PolicyInitialization.prependOne p i hi) level eta flat proportional T =
      payoff S p level eta flat proportional T - intervention flat proportional (level i) (level initial) := by
  unfold payoff
  have he : (fun ω => SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta
      (PolicyInitialization.prependOne p i hi).process (S).process T ω -
      charge level flat proportional (PolicyInitialization.prependOne p i hi) T ω) =ᵐ[μ]
      fun ω => (SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω -
        charge level flat proportional p T ω) - intervention flat proportional (level i) (level initial) := by
    filter_upwards [runningReward_prependOne S p level eta i hi, charge_prependOne p level flat proportional i hi]
      with ω hr hc
    rw [hr T, hc T]
    ring
  rw [integral_congr_ae he, integral_sub (hnet T) (integrable_const _), integral_const]
  simp

omit [Fintype Label] [MeasurableSingletonClass Label] in
theorem average_prependOne (level : Label → ℝ) (eta flat proportional : ℝ)
    (hnet : ∀ T, Integrable (fun ω => SwitchingRewardIntegrability.runningReward level (fun _ => 0)
      eta p.process (S).process T ω - charge level flat proportional p T ω) μ)
    {g : ℝ} (havg : Tendsto (fun t : ℝ => payoff S p level eta flat proportional t.toNNReal / t)
      atTop (𝓝 g)) (i : Label) (hi : initial ≠ i) :
    Tendsto (fun t : ℝ => payoff S (PolicyInitialization.prependOne p i hi) level eta flat proportional
      t.toNNReal / t) atTop (𝓝 g) := by
  have hz : Tendsto (fun t : ℝ => intervention flat proportional (level i) (level initial) / t)
      atTop (𝓝 0) := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_div_atTop _
  have ht := havg.sub hz
  simp only [sub_zero] at ht
  apply ht.congr
  intro t
  rw [payoff_prependOne S p level eta flat proportional hnet i hi]
  ring

end Policies

section Constructed
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {k : ℕ} (hk : 0 < k) {entry : ℝ} (crossing : Fin k → ℝ) (he : 0 < entry)
  (hentry : ∀ r, entry < crossing r)
  (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "P" => PathCycleControl.actualPolicy hBF hBmeas hBcont hnull F x hF hx
  hk entry crossing hentry hcross
local notation "D" => PathCycleOccupation.duration F entry crossing

include he in
/-- An actual unit-charge, zero-reward clock proves finite expected counts
and the exact intervention rate. It also handles zero mixed charges. -/
theorem count_rate :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count (P).times T ω : ℝ)) μ) ∧
    Tendsto (fun t : ℝ => ControlCountRate.expectedCount (P) t.toNNReal / t)
      atTop (𝓝 (((k : ℝ) + 1) / D)) := by
  have hc := PathCycleControl.count_integrable_and_gain hBF hBmeas hBcont hnull F x hF hx
    hk crossing he hentry hcross 0 1 (fun _ => 0) (by norm_num)
  have hg : PathCyclePoisson.gain hk F 0 1 entry crossing (fun _ => 0) =
      -(((k : ℝ) + 1) / D) := by
    rw [PathCyclePoisson.gain, PathCycleReward.objective_eq hk crossing hF he hentry hcross]
    simp [PairCost.meanReward, CycleNumerator.numerator, CycleNumerator.pairResidual,
      Fintype.card_fin]
    ring
  have ht := ControlCountRate.payoff_average_tendsto S (P) (fun _ => 0) (fun _ => 0)
    0 1 (by norm_num) hc.1 hc.2.1
  rw [hg] at ht
  have heq (T : ℝ≥0) : ControlCountRate.payoff S (P) (fun _ => 0) (fun _ => 0) 0 1 T =
      -ControlCountRate.expectedCount (P) T := by
    simp [ControlCountRate.payoff, ControlCountRate.expectedCount,
      SwitchingRewardIntegrability.runningReward, SwitchingRewardIntegrability.rewardRate,
      OccupationPremium.reward, integral_neg]
  simp_rw [heq, neg_div] at ht
  exact ⟨hc.1, by simpa only [neg_neg] using ht.neg⟩

include he in
/-- The literal expected flat payoff of the same actual policy has the
analytic limit at every real charge, including zero. -/
theorem flat_average (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    Tendsto (fun t : ℝ => ControlCountRate.payoff S (P) level (fun _ => 0) eta cost t.toNNReal / t)
      atTop (𝓝 (PathCyclePoisson.gain hk F eta cost entry crossing level)) := by
  have hc := PathCycleControl.count_integrable_and_gain hBF hBmeas hBcont hnull F x hF hx
    hk crossing he hentry hcross eta 1 level (by norm_num)
  have ht := ControlCountRate.payoff_average_tendsto S (P) level (fun _ => 0)
    eta 1 (by norm_num) hc.1 hc.2.1
  have hn := (count_rate hBF hBmeas hBcont hnull F x hF hx hk crossing he hentry hcross).2
  have hgain : PathCyclePoisson.gain hk F eta cost entry crossing level =
      PathCyclePoisson.gain hk F eta 1 entry crossing level + (1 - cost) * (((k : ℝ) + 1) / D) := by
    simp only [PathCyclePoisson.gain,
      PathCycleReward.objective_eq hk crossing hF he hentry hcross eta cost level,
      PathCycleReward.objective_eq hk crossing hF he hentry hcross eta 1 level,
      CycleNumerator.numerator, Fintype.card_fin]
    ring
  rw [hgain]
  apply (ht.add (hn.const_mul (1 - cost))).congr
  intro t
  rw [ControlCountRate.payoff_cost_affine S (P) level (fun _ => 0) eta 1 cost _ (hc.1 _)]
  ring

/-- Exact marked-cost telescoping for the actual aligned phase policy. -/
theorem actual_charge (flat proportional : ℝ) (level : Fin (k + 1) → ℝ)
    (hlevel : Monotone level) :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      charge level flat proportional (P) T ω =
        effectiveCost flat proportional level * (SwitchingCount.count (P).times T ω : ℝ) +
          potential proportional level ((P).process T ω) -
            potential proportional level (PathCyclePolicy.phase k (PathCyclePolicy.initialOffset entry x)) := by
  apply charge_eq_of_potential
  apply Eventually.of_forall
  intro ω n hn
  have hd : (P).labels n ω = PathCycleOccupation.destination ((P).labels (n - 1) ω) := by
    change PathCyclePolicy.phase k (n + PathCyclePolicy.initialOffset entry x) =
      PathCycleOccupation.destination (PathCyclePolicy.phase k (n - 1 + PathCyclePolicy.initialOffset entry x))
    rw [show n + PathCyclePolicy.initialOffset entry x =
      (n - 1 + PathCyclePolicy.initialOffset entry x) + 1 by omega, PathCyclePolicy.phase_succ]
  rw [hd]
  exact intervention_eq_potential flat proportional hlevel _

include he in
/-- The actual net marked payoff is integrable and its deterministic-time
expected average equals the explicit mixed-cycle reward ratio. -/
theorem actual_average (eta flat proportional : ℝ) (level : Fin (k + 1) → ℝ)
    (hlevel : Monotone level) :
    (∀ T : ℝ≥0, Integrable (fun ω =>
      SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta (P).process (S).process T ω -
        charge level flat proportional (P) T ω) μ) ∧
    Tendsto (fun t : ℝ => payoff S (P) level eta flat proportional t.toNNReal / t) atTop
      (𝓝 (PairCost.meanReward eta (level 0) +
        MixedCycleCosts.numerator F eta flat proportional level crossing entry / D)) := by
  have hn := (count_rate hBF hBmeas hBcont hnull F x hF hx hk crossing he hentry hcross).1
  have hcharge := actual_charge hBF hBmeas hBcont hnull F x hF hx hk crossing hentry hcross
    flat proportional level hlevel
  have ht := payoff_average_of_potential S (P) level eta flat proportional
    (effectiveCost flat proportional level) (potential proportional level) hcharge hn
    (flat_average hBF hBmeas hBcont hnull F x hF hx hk crossing he hentry hcross
      eta (effectiveCost flat proportional level) level)
  have heq : PathCyclePoisson.gain hk F eta (effectiveCost flat proportional level) entry crossing level =
      PairCost.meanReward eta (level 0) +
        MixedCycleCosts.numerator F eta flat proportional level crossing entry / D := by
    rw [PathCyclePoisson.gain, PathCycleReward.objective_eq hk crossing hF he hentry hcross,
      effective_numerator F eta flat proportional hlevel crossing entry]
  rw [heq] at ht
  refine ⟨?_, ht⟩
  intro T
  exact (SwitchingRewardIntegrability.runningReward_integrable level (fun _ => 0) eta
    (P).process_measurable (S).measurable T ((S).integrable_prod T)).sub
      (charge_integrable_of_potential (P) level flat proportional
        (effectiveCost flat proportional level) (potential proportional level) hcharge hn T)

include he hnull hk hentry hcross in
/-- All prescribed initial labels are reached by a genuinely charged
initial intervention. Its literal mixed mark is retained before vanishing
in the time-average limit. -/
theorem exists_initialized (eta flat proportional : ℝ) (level : Fin (k + 1) → ℝ)
    (hlevel : Monotone level) (initial : Fin (k + 1)) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      (∀ T : ℝ≥0, Integrable (fun ω =>
        SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω -
          charge level flat proportional p T ω) μ) ∧
      Tendsto (fun t : ℝ => payoff S p level eta flat proportional t.toNNReal / t) atTop
        (𝓝 (PairCost.meanReward eta (level 0) +
          MixedCycleCosts.numerator F eta flat proportional level crossing entry / D)) ∧
      gain S p level eta flat proportional =
        ((PairCost.meanReward eta (level 0) +
          MixedCycleCosts.numerator F eta flat proportional level crossing entry / D : ℝ) : EReal) := by
  classical
  have hn := (count_rate hBF hBmeas hBcont hnull F x hF hx hk crossing he hentry hcross).1
  have ha := actual_average hBF hBmeas hBcont hnull F x hF hx hk crossing he hentry hcross
    eta flat proportional level hlevel
  by_cases hi : initial = PathCyclePolicy.phase k (PathCyclePolicy.initialOffset entry x)
  · subst initial
    exact ⟨P, hn, ha.1, ha.2, (EReal.tendsto_coe.mpr ha.2).liminf_eq⟩
  · let q := PolicyInitialization.prependOne (P) initial (Ne.symm hi)
    have hqn : ∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ := by
      intro T
      simpa only [PolicyInitializationGain.transfer, hi, dite_false] using
        (PolicyInitializationGain.transfer_count_integrable_iff (P) initial T).2 (hn T)
    have hqi := net_integrable_prependOne S (P) level eta flat proportional ha.1 initial (Ne.symm hi)
    have hqa := average_prependOne S (P) level eta flat proportional ha.1 ha.2 initial (Ne.symm hi)
    exact ⟨q, hqn, hqi, hqa, (EReal.tendsto_coe.mpr hqa).liminf_eq⟩

include he hnull hk hentry hcross in
/-- A positive actual mixed numerator yields an actual strictly improving
policy from every prescribed initial label. Count and payoff integrability
are conclusions, including in the purely proportional and zero-charge cases. -/
theorem exists_strict_improvement (eta flat proportional : ℝ) (level : Fin (k + 1) → ℝ)
    (hlevel : Monotone level)
    (hprofit : 0 < MixedCycleCosts.numerator F eta flat proportional level crossing entry)
    (initial : Fin (k + 1)) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      (∀ T : ℝ≥0, Integrable (fun ω =>
        SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω -
          charge level flat proportional p T ω) μ) ∧
      (PairCost.meanReward eta (level 0) : EReal) < gain S p level eta flat proportional := by
  obtain ⟨p, hn, hi, _, hg⟩ := exists_initialized hBF hBmeas hBcont hnull F x hF hx
    hk crossing he hentry hcross eta flat proportional level hlevel initial
  refine ⟨p, hn, hi, ?_⟩
  rw [hg]
  exact_mod_cast lt_add_of_pos_right (PairCost.meanReward eta (level 0))
    (div_pos hprofit (PathCycleOccupation.duration_pos hk crossing hF he hentry))


include hnull hk in
/-- A finite, checkable adjusted-edge surplus constructs a strictly
improving actual mixed-cost policy. The positive entry and the correctly
ordered actual crossings are constructed, rather than assumed. -/
theorem exists_improving_of_surplus (eta flat proportional : ℝ) (heta : 0 < eta)
    (level : Fin (k + 1) → ℝ) (hlevel : StrictMono level)
    (hm : ∀ r : Fin k, eta < (level r.castSucc + level r.succ) / 2)
    (hsurplus : ((k : ℝ) + 1) * flat <
      ∑ r : Fin k, MixedCycleCosts.edgeWeight F eta proportional (level r.castSucc) (level r.succ))
    (initial : Fin (k + 1)) :
    ∃ p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial,
      (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      (∀ T : ℝ≥0, Integrable (fun ω =>
        SwitchingRewardIntegrability.runningReward level (fun _ => 0) eta p.process (S).process T ω -
          charge level flat proportional p T ω) μ) ∧
      (PairCost.meanReward eta (level 0) : EReal) < gain S p level eta flat proportional := by
  obtain ⟨crossing, hr, entry, he, hentry, hp⟩ :=
    MixedCycleCosts.exists_positive_ratio hk hF heta level hlevel hm hsurplus
  have hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i := by
    intro i j hij
    exact MixedCycleCosts.crossings_strictAnti hF heta hlevel hm (fun r => (hr r).2)
      (show i < j by change i.val < j.val; omega)
  have hn := (div_pos_iff_of_pos_right
    (CycleNumerator.duration_pos hF he (hentry ⟨0, hk⟩))).1 hp
  exact exists_strict_improvement hBF hBmeas hBcont hnull F x hF hx hk crossing he hentry hcross
    eta flat proportional level hlevel.monotone hn initial

end Constructed

end ItoPort.MixedCycleControl
