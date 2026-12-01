import ItoPort.InfiniteCountLongRun
import ItoPort.SwitchingLabel
import MathFin.Foundations.ItoIntegralCLM
import Switching.OccupationPremium

/-!
# Integrability of actual finite-menu accumulated running rewards

The selected reward is the existing affine state reward
`level i * eta - fee i - level i ^ 2 / 2 * x`. Finite sums of its constant
and state coefficients give an explicit bound by `C + D * |x|`, uniformly
over every label. Joint measurability of the label and state processes,
together with finite-horizon product L¹ integrability of the state, then
implies product integrability of the selected reward. Fubini supplies L¹
integrability of its actual time integral.

No sign restrictions on the levels, fees, premium, or state are needed, and
no initial label or initial state is fixed. Finite-horizon state first-moment
integrability remains an explicit input to be supplied by CIR moment results;
integrability of the desired accumulated running reward is proved here.
-/

noncomputable section

namespace ItoPort.SwitchingRewardIntegrability

open MeasureTheory Filter
open MathFin.ItoIntegralCLM
open scoped NNReal ENNReal BigOperators Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} [Fintype Label] {μ : Measure Ω}

/-- A concrete finite-menu bound for the absolute constant reward term. -/
def constantBound (level fee : Label → ℝ) (eta : ℝ) : ℝ :=
  ∑ i, |level i * eta - fee i|

/-- A concrete finite-menu bound for the nonnegative state coefficient. -/
def stateBound (level : Label → ℝ) : ℝ :=
  ∑ i, level i ^ 2 / 2

theorem constantBound_nonneg (level fee : Label → ℝ) (eta : ℝ) :
    0 ≤ constantBound level fee eta :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem stateBound_nonneg (level : Label → ℝ) :
    0 ≤ stateBound level :=
  Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))

/-- The actual affine reward has a uniform finite-menu linear growth bound. -/
theorem abs_reward_le (level fee : Label → ℝ) (eta : ℝ) (i : Label) (x : ℝ) :
    |Switching.OccupationPremium.reward level fee id eta i x| ≤
      constantBound level fee eta + stateBound level * |x| := by
  have hc : |level i * eta - fee i| ≤ constantBound level fee eta := by
    exact Finset.single_le_sum
      (f := fun j => |level j * eta - fee j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hd : level i ^ 2 / 2 ≤ stateBound level := by
    exact Finset.single_le_sum (f := fun j => level j ^ 2 / 2)
      (fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)) (Finset.mem_univ i)
  have hdi : 0 ≤ level i ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  calc
    |Switching.OccupationPremium.reward level fee id eta i x| ≤
        |level i * eta - fee i| + |level i ^ 2 / 2 * x| := abs_sub _ _
    _ = |level i * eta - fee i| + (level i ^ 2 / 2) * |x| := by
      rw [abs_mul, abs_of_nonneg hdi]
    _ ≤ constantBound level fee eta + stateBound level * |x| :=
      add_le_add hc (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

/-- Reward actually selected by the time-dependent menu label. -/
def rewardRate (level fee : Label → ℝ) (eta : ℝ)
    (α : ℝ≥0 → Ω → Label) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Switching.OccupationPremium.reward level fee id eta (α t ω) (X t ω)

omit [Fintype Label] in
/-- The definition agrees with the displayed running-reward formula. -/
theorem rewardRate_eq (level fee : Label → ℝ) (eta : ℝ)
    (α : ℝ≥0 → Ω → Label) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    rewardRate level fee eta α X t ω =
      level (α t ω) * eta - (level (α t ω) ^ 2 / 2) * X t ω - fee (α t ω) := by
  unfold rewardRate Switching.OccupationPremium.reward
  simp only [id_eq]
  ring

/-- The actual accumulated reward uses finite-horizon Lebesgue time measure. -/
def runningReward (level fee : Label → ℝ) (eta : ℝ)
    (α : ℝ≥0 → Ω → Label) (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t, rewardRate level fee eta α X t ω ∂timeMeasure_T T

variable [MeasurableSpace Label] [MeasurableSingletonClass Label]

theorem measurable_rewardRate (level fee : Label → ℝ) (eta : ℝ)
    {α : ℝ≥0 → Ω → Label} {X : ℝ≥0 → Ω → ℝ}
    (hα : Measurable (Function.uncurry α)) (hX : Measurable (Function.uncurry X)) :
    Measurable (Function.uncurry (rewardRate level fee eta α X)) := by
  have hl := (measurable_of_countable level).comp hα
  have hf := (measurable_of_countable fee).comp hα
  exact ((hl.mul_const eta).sub hf).sub (((hl.pow_const 2).div_const 2).mul hX)

omit [MeasurableSpace Label] [MeasurableSingletonClass Label] in
theorem abs_rewardRate_le (level fee : Label → ℝ) (eta : ℝ)
    (α : ℝ≥0 → Ω → Label) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    |rewardRate level fee eta α X t ω| ≤
      constantBound level fee eta + stateBound level * |X t ω| :=
  abs_reward_le level fee eta (α t ω) (X t ω)

section FiniteMeasure

variable [IsFiniteMeasure μ]

set_option backward.isDefEq.respectTransparency false in
/-- The finite-menu growth bound and the actual state product moment imply
product integrability of the selected reward. -/
theorem rewardRate_integrable_prod (level fee : Label → ℝ) (eta : ℝ)
    {α : ℝ≥0 → Ω → Label} {X : ℝ≥0 → Ω → ℝ}
    (hα : Measurable (Function.uncurry α)) (hX : Measurable (Function.uncurry X))
    (T : ℝ≥0) (hXT : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ)) :
    Integrable (Function.uncurry (rewardRate level fee eta α X))
      ((timeMeasure_T T).prod μ) := by
  have hdom : Integrable (fun z : ℝ≥0 × Ω =>
      constantBound level fee eta + stateBound level * |X z.1 z.2|)
      ((timeMeasure_T T).prod μ) := by
    exact (integrable_const (constantBound level fee eta)).add
      (hXT.abs.const_mul (stateBound level))
  apply hdom.mono'
    (measurable_rewardRate level fee eta hα hX).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, Function.uncurry] using
      abs_rewardRate_le level fee eta α X z.1 z.2

/-- Fubini proves integrability of the actual time-integrated reward; this is
the `hR` needed by the extended-payoff branch. -/
theorem runningReward_integrable (level fee : Label → ℝ) (eta : ℝ)
    {α : ℝ≥0 → Ω → Label} {X : ℝ≥0 → Ω → ℝ}
    (hα : Measurable (Function.uncurry α)) (hX : Measurable (Function.uncurry X))
    (T : ℝ≥0) (hXT : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ)) :
    Integrable (runningReward level fee eta α X T) μ :=
  (rewardRate_integrable_prod level fee eta hα hX T hXT).integral_prod_right

/-- The accumulated expected reward is the genuine product integral of the
selected reward, with integrability already established. -/
theorem integral_runningReward (level fee : Label → ℝ) (eta : ℝ)
    {α : ℝ≥0 → Ω → Label} {X : ℝ≥0 → Ω → ℝ}
    (hα : Measurable (Function.uncurry α)) (hX : Measurable (Function.uncurry X))
    (T : ℝ≥0) (hXT : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ)) :
    (∫ ω, runningReward level fee eta α X T ω ∂μ) =
      ∫ z, rewardRate level fee eta α X z.1 z.2 ∂(timeMeasure_T T).prod μ :=
  (integral_prod_symm _ (rewardRate_integrable_prod level fee eta hα hX T hXT)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The fee-free manuscript reward is included without additional assumptions. -/
theorem runningReward_noFees_integrable (level : Label → ℝ) (eta : ℝ)
    {α : ℝ≥0 → Ω → Label} {X : ℝ≥0 → Ω → ℝ}
    (hα : Measurable (Function.uncurry α)) (hX : Measurable (Function.uncurry X))
    (T : ℝ≥0) (hXT : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ)) :
    Integrable (fun ω => ∫ t,
      level (α t ω) * eta - level (α t ω) ^ 2 / 2 * X t ω ∂timeMeasure_T T) μ := by
  apply (runningReward_integrable level (fun _ => 0) eta hα hX T hXT).congr
  filter_upwards with ω
  simp only [runningReward, rewardRate, Switching.OccupationPremium.reward, sub_zero, id_eq]

/-- The actual extended expected gain, with reward integrability derived from
the state moment rather than assumed. -/
def expectedGain (level fee : Label → ℝ) (eta : ℝ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ n, 1 ≤ n → Measurable (τ n))
    (α : ℝ≥0 → Ω → Label) (X : ℝ≥0 → Ω → ℝ)
    (hα : Measurable (Function.uncurry α)) (hX : Measurable (Function.uncurry X))
    (hXT : ∀ T, Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    (c : ℝ) (hc : 0 ≤ c) (T : ℝ≥0) : EReal :=
  InfiniteCountLongRun.switchingExpectedGain τ hτ μ c hc
    (runningReward level fee eta α X)
    (fun T => runningReward_integrable level fee eta hα hX T (hXT T)) T

/-- Infinite expected actual switch count makes the actual finite-menu
long-run payoff minus infinity. Running-reward L¹ is discharged by Fubini. -/
theorem liminf_expectedGain_eq_bot (level fee : Label → ℝ) (eta : ℝ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (hτ : ∀ n, 1 ≤ n → Measurable (τ n))
    (hfinite : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ, (SwitchingCount.indices τ T ω).Finite)
    (α : ℝ≥0 → Ω → Label) (X : ℝ≥0 → Ω → ℝ)
    (hα : Measurable (Function.uncurry α)) (hX : Measurable (Function.uncurry X))
    (hXT : ∀ T, Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    {c : ℝ} (hc : 0 < c) {S : ℝ≥0}
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    liminf (fun T : ℝ =>
      expectedGain level fee eta τ hτ α X hα hX hXT c hc.le T.toNNReal /
        (T : EReal)) atTop = ⊥ :=
  InfiniteCountLongRun.liminf_real_switchingAverageGain_eq_bot_of_ae_finite_indices
    τ hτ hc hfinite (runningReward level fee eta α X)
    (fun T => runningReward_integrable level fee eta hα hX T (hXT T)) hS

/-- The actual label chosen from the switch count and indexed labels has
integrable accumulated reward, with joint label measurability derived. -/
theorem process_runningReward_integrable (level fee : Label → ℝ) (eta : ℝ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n))
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    (T : ℝ≥0) (hXT : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ)) :
    Integrable (runningReward level fee eta (SwitchingLabel.process τ ι) X T) μ :=
  runningReward_integrable level fee eta
    (SwitchingLabel.measurable_uncurry_process τ ι hτ hι) hX T hXT

/-- Stopping-time-measurable intervention labels also discharge joint label
measurability in the reward integrability theorem. -/
theorem process_runningReward_integrable_of_stoppingTime
    (level fee : Label → ℝ) (eta : ℝ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (𝓕 : Filtration ℝ≥0 mΩ) (hτ : ∀ n, 1 ≤ n → IsStoppingTime 𝓕 (τ n))
    (hι0 : Measurable[𝓕 0] (ι 0))
    (hι : ∀ n (hn : 1 ≤ n), Measurable[(hτ n hn).measurableSpace] (ι n))
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    (T : ℝ≥0) (hXT : Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ)) :
    Integrable (runningReward level fee eta (SwitchingLabel.process τ ι) X T) μ :=
  runningReward_integrable level fee eta
    (SwitchingLabel.measurable_uncurry_process_of_stoppingTime τ ι 𝓕 hτ hι0 hι) hX T hXT

/-- The infinite-expected-count branch for the actual switch-count label
process and actual accumulated affine running reward. -/
theorem liminf_process_expectedGain_eq_bot (level fee : Label → ℝ) (eta : ℝ)
    (τ : ℕ → Ω → WithTop ℝ≥0) (ι : ℕ → Ω → Label)
    (hτ : ∀ n, 1 ≤ n → Measurable (τ n)) (hι : ∀ n, Measurable (ι n))
    (hfinite : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ, (SwitchingCount.indices τ T ω).Finite)
    (X : ℝ≥0 → Ω → ℝ) (hX : Measurable (Function.uncurry X))
    (hXT : ∀ T, Integrable (Function.uncurry X) ((timeMeasure_T T).prod μ))
    {c : ℝ} (hc : 0 < c) {S : ℝ≥0}
    (hS : (∫⁻ ω, (SwitchingCount.count τ S ω : ℝ≥0∞) ∂μ) = ∞) :
    liminf (fun T : ℝ =>
      expectedGain level fee eta τ hτ (SwitchingLabel.process τ ι) X
        (SwitchingLabel.measurable_uncurry_process τ ι hτ hι) hX hXT c hc.le T.toNNReal /
        (T : EReal)) atTop = ⊥ :=
  liminf_expectedGain_eq_bot level fee eta τ hτ hfinite (SwitchingLabel.process τ ι) X
    (SwitchingLabel.measurable_uncurry_process τ ι hτ hι) hX hXT hc hS

end FiniteMeasure

end ItoPort.SwitchingRewardIntegrability
