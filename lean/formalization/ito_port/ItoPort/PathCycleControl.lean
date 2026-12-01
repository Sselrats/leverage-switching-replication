import ItoPort.PathCyclePolicy
import ItoPort.CalibratedPolicyGain
import ItoPort.CIRBiasIto

/-!
# The actual ordered cycle as a stochastic switching control

The initial phase is chosen by the explicit alignment rotation. Positive
indices are the actual successive threshold hitting times, including a
possible first intervention at zero. No expected return time or renewal
identity enters the construction. The actual bias Itô formula gives genuine
finite expected switch counts and convergence of the expected deterministic-
time payoff to the explicit Green-objective gain.
-/

noncomputable section
namespace ItoPort.PathCycleControl
open MeasureTheory ProbabilityTheory Filter Set Switching
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology BigOperators

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} {k : ℕ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The concrete finite-phase policy, starting in its aligned deterministic
phase. Adaptedness is supplied by the actual constructed CIR solution below. -/
def policy (hk : 0 < k) (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (hS : StronglyAdapted 𝓕 S.process) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕
      (PathCyclePolicy.phase k (PathCyclePolicy.initialOffset entry x)) where
  times := PathCyclePolicy.timesOffset S.process entry crossing (PathCyclePolicy.initialOffset entry x)
  labels := fun n _ => PathCyclePolicy.phase k (n + PathCyclePolicy.initialOffset entry x)
  initial_time := fun _ => rfl
  initial_label := fun _ => by simp
  stopping := fun n _ => PathCyclePolicy.isStoppingTime_offset entry crossing _ hS S.continuous n
  label_measurable := fun _ _ => measurable_const
  ordered := ae_of_all _ fun outcome n m hnm =>
    PathCyclePolicy.timesOffset_mono entry crossing _ outcome (Nat.add_le_add_right hnm 1)
  no_accumulation := ae_of_all _ <|
    PathCyclePolicy.noAccumulation_offset hk entry crossing hentry hcross _ S.continuous
  changes_label := ae_of_all _ fun _ n _ => by
    simpa only [Nat.add_right_comm n 1 (PathCyclePolicy.initialOffset entry x)] using
      PathCyclePolicy.phase_succ_ne hk (n + PathCyclePolicy.initialOffset entry x)

theorem policy_process (hk : 0 < k) (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (hS : StronglyAdapted 𝓕 S.process) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    (policy hk S hS entry crossing hentry hcross).process =
      PathCyclePolicy.processOffset S.process entry crossing (PathCyclePolicy.initialOffset entry x) :=
  rfl

/-- Each phase has exactly its outgoing threshold as a possible positive C2 seam. -/
def knots (entry : ℝ) (crossing : Fin k → ℝ) (i : Fin (k + 1)) : Finset ℝ :=
  {PathCycleOccupation.switchPoint entry crossing i}

theorem bias_C2 (hk : 0 < k) (crossing : Fin k → ℝ) {entry : ℝ}
    (hF : 1 < F) (he : 0 < entry) (eta cost : ℝ) (level : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) :
    ContDiffOn ℝ 2 (PathCyclePoisson.bias hk F eta cost entry crossing level i)
      (Ioi 0 \ (knots entry crossing i : Set ℝ)) := by
  intro y hy
  have hne : y ≠ PathCycleOccupation.switchPoint entry crossing i := by
    simpa only [knots, Finset.coe_singleton, mem_singleton_iff] using hy.2
  have hd : ContDiffAt ℝ 2 (PathCyclePoisson.bias hk F eta cost entry crossing level i) y := by
    refine Fin.cases ?_ (fun j => ?_) i hne
    · intro hn
      exact PathCyclePoisson.bias_C2At_zero hk crossing hF he hn eta cost level
    · intro hn
      exact PathCyclePoisson.bias_C2At_succ hk crossing hF j hy.1 hn eta cost level
  exact hd.contDiffWithinAt

/-- The actual zero-contact representative used by the proved bias Itô formula. -/
def rate (hk : 0 < k) (F eta cost entry : ℝ) (crossing : Fin k → ℝ)
    (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : ℝ → ℝ :=
  CIRBiasIto.generator F (PathCyclePoisson.bias hk F eta cost entry crossing level i)
    (knots entry crossing i)

theorem rate_measurable (hk : 0 < k) (F eta cost entry : ℝ) (crossing : Fin k → ℝ)
    (level : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    Measurable (rate hk F eta cost entry crossing level i) := by
  classical
  unfold rate CIRBiasIto.generator
  apply Measurable.ite (knots entry crossing i).measurableSet measurable_const
  exact ((measurable_const.sub measurable_id).mul (measurable_deriv _)).add
    ((measurable_id.div_const F).mul (measurable_deriv (deriv _)))

theorem rate_bound (hk : 0 < k) {entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, 0 < y →
      |rate hk F eta cost entry crossing level i y| ≤ C * (1 + |y|) := by
  obtain ⟨C, hC, hg⟩ := PathCyclePoisson.bias_generator_bound hk crossing hF he hentry eta cost level
  refine ⟨C, hC, fun i y hy => ?_⟩
  rw [abs_of_pos hy]
  exact CIRBiasIto.generator_abs_le hC (fun z hz hne =>
    hg i z hz (by simpa only [knots, Finset.mem_singleton] using hne)) hy

theorem occupied_not_mem_knots {entry y : ℝ} {crossing : Fin k → ℝ} {i : Fin (k + 1)}
    (hocc : PathCyclePolicy.occupied entry crossing i y) : y ∉ knots entry crossing i := by
  have hne : y ≠ PathCycleOccupation.switchPoint entry crossing i := by
    refine Fin.cases ?_ (fun j => ?_) i hocc
    · intro h
      exact (PathCyclePolicy.occupied_zero entry y crossing |>.mp h).ne.symm
    · intro h
      exact (PathCyclePolicy.occupied_succ entry y crossing j |>.mp h).ne
  simpa only [knots, Finset.mem_singleton] using hne

/-- Holding calibration holds pointwise for the full, untruncated policy.
Its post-switch label lies on the strict occupied side even at an intervention. -/
theorem holding (hk : 0 < k) (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (hS : StronglyAdapted 𝓕 S.process) {entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (t : ℝ≥0) (outcome : Ω) :
    rate hk F eta cost entry crossing level
        ((policy hk S hS entry crossing hentry hcross).process t outcome) (S.process t outcome) +
      SwitchingRewardIntegrability.rewardRate level (fun _ => 0) eta
        (policy hk S hS entry crossing hentry hcross).process S.process t outcome =
      PathCyclePoisson.gain hk F eta cost entry crossing level := by
  have ho := PathCyclePolicy.occupied_region_initial hk entry crossing hentry hcross S.continuous
    (S.initial outcome) t
  change rate hk F eta cost entry crossing level
      (PathCyclePolicy.processOffset S.process entry crossing (PathCyclePolicy.initialOffset entry x) t outcome)
      (S.process t outcome) + _ = _
  rw [rate, CIRBiasIto.generator_eq (occupied_not_mem_knots ho)]
  rw [PathCyclePolicy.generator_at_occupied hk crossing hF he eta cost level _
    (S.positive t outcome) ho, SwitchingRewardIntegrability.rewardRate_eq]
  unfold GeneratorIdentity.reward
  dsimp only [policy, CIRSwitchingControl.Policy.process, PathCyclePolicy.processOffset]
  ring

/-- Every counted finite intervention is calibrated, including index one
when its actual hitting time is zero. -/
theorem jump (hk : 0 < k) (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
    (hS : StronglyAdapted 𝓕 S.process) {entry : ℝ} (crossing : Fin k → ℝ)
    (hF : 1 < F) (he : 0 < entry) (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
    (eta cost : ℝ) (level : Fin (k + 1) → ℝ) {n : ℕ} (hn : 1 ≤ n) {outcome : Ω}
    (ht : (policy hk S hS entry crossing hentry hcross).times n outcome < ⊤) :
    SwitchingTelescoping.switchJump (policy hk S hS entry crossing hentry hcross).times
      (policy hk S hS entry crossing hentry hcross).labels S.process
      (PathCyclePoisson.bias hk F eta cost entry crossing level) n outcome = cost := by
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp ht.ne
  exact PathCyclePolicy.switchJump_eq_cost_offset hk crossing hF he hentry hcross eta cost level
    (PathCyclePolicy.initialOffset entry x) S.continuous hn hT.symm.le

section Constructed
variable (hBF : IsFilteredPreBrownian B 𝓕 μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ outcome, Continuous fun t => B t outcome)
  (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx

/-- The actual phase policy on the constructed CIR process, adapted to the
supplied Brownian filtration. The phase at index zero is deterministic. -/
def actualPolicy (hk : 0 < k) (entry : ℝ) (crossing : Fin k → ℝ)
    (hentry : ∀ i, entry < crossing i)
    (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i) :
    CIRSwitchingControl.Policy (μ := μ) 𝓕
      (PathCyclePolicy.phase k (PathCyclePolicy.initialOffset entry x)) :=
  policy hk S (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
    entry crossing hentry hcross

variable (hk : 0 < k) {entry : ℝ} (crossing : Fin k → ℝ) (he : 0 < entry)
  (hentry : ∀ i, entry < crossing i)
  (hcross : ∀ i j : Fin k, i.val + 1 = j.val → crossing j < crossing i)
  (eta cost : ℝ) (level : Fin (k + 1) → ℝ) (hcost : 0 < cost)

local notation "P" => actualPolicy hBF hBmeas hBcont hnull F x hF hx hk entry crossing hentry hcross
local notation "u" => PathCyclePoisson.bias hk F eta cost entry crossing level
local notation "L" => rate hk F eta cost entry crossing level
local notation "g" => PathCyclePoisson.gain hk F eta cost entry crossing level

include he

/-- The complete cycle realization: genuine finite expected counts, the
deterministic-time payoff limit, and its actual liminf gain. All stochastic
identities are obtained from the proved finite-contact bias Itô theorem. -/
theorem count_integrable_and_gain :
    (∀ T : ℝ≥0, Integrable (fun outcome => (SwitchingCount.count (P).times T outcome : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level (fun _ => 0) eta cost hcost.le P t.toNNReal /
          (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S level (fun _ => 0) eta cost hcost.le P = (g : EReal) := by
  classical
  obtain ⟨K, hK, hb⟩ := PathCyclePoisson.bias_uniform_bounds hk crossing hF he hentry eta cost level
  obtain ⟨C, hC, hg⟩ := PathCyclePoisson.bias_generator_bound hk crossing hF he hentry eta cost level
  have hfirst (i : Fin (k + 1)) : ContDiffOn ℝ 1 (u i) (Ioi 0) :=
    (PathCyclePoisson.bias_C1 hk crossing hF he eta cost level i).contDiffOn
  have hsecond (i : Fin (k + 1)) :
      ContDiffOn ℝ 2 (u i) (Ioi 0 \ (knots entry crossing i : Set ℝ)) :=
    bias_C2 hk crossing hF he eta cost level i
  have hgrowth (i : Fin (k + 1)) (y : ℝ) (hy : 0 < y) (hn : y ∉ knots entry crossing i) :
      |GeneratorIdentity.generator F (u i) y| ≤ C * (1 + y) :=
    hg i y hy (by simpa only [knots, Finset.mem_singleton] using hn)
  have hnoise (T : ℝ≥0) (i : Fin (k + 1)) :
      ∃ M : ℝ≥0 → Ω → ℝ, Martingale M 𝓕 μ ∧
        (∀ outcome, Continuous fun t => M t outcome) ∧
        (∀ᵐ outcome ∂μ, ∀ t : ℝ≥0, t ≤ T →
          u i ((S).process t outcome) = u i ((S).process 0 outcome) +
            (∫ s, L i ((S).process s outcome) ∂timeMeasure_T t) + M t outcome) := by
    obtain ⟨M, hMc, hMm, _, _, heq⟩ := CIRBiasIto.exists_filtered_formula
      hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
      (hfirst i) hK (fun y _ => (hb i y).1) (knots entry crossing i) (hsecond i)
      hC (hgrowth i) T hBF hnull
    refine ⟨M, hMm, hMc, ?_⟩
    filter_upwards [heq] with outcome ho t ht
    simpa only [rate, CIRConstructedProcess.construct, CIRUnclippedPath.process_zero] using ho t ht
  choose M hMm hMc hformula using hnoise
  apply CalibratedPolicyGain.gain_eq_of_modewise_formula S P u L
    (fun i => (PathCyclePoisson.bias_C1 hk crossing hF he eta cost level i).continuous.measurable)
    (fun i y _ => (PathCyclePoisson.bias_C1 hk crossing hF he eta cost level i).differentiable one_ne_zero y)
    (fun i => ⟨K, hK, fun y _ => (hb i y).1⟩)
    (rate_measurable hk F eta cost entry crossing level) (C := C) ?_
    M hMm hMc ?_ level (fun _ => 0) eta g cost hcost ?_ ?_
  · intro i y hy
    simpa only [rate, abs_of_pos hy] using CIRBiasIto.generator_abs_le hC (hgrowth i) hy
  · intro T
    exact ae_all_iff.mpr (hformula T)
  · exact ae_of_all _ fun outcome n hn ht =>
      jump hk S (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
        crossing hF he hentry hcross eta cost level hn ht
  · intro T
    exact ae_of_all _ fun z =>
      holding hk S (CIRConstructedProcess.adapted_to_filtered hBF hBmeas hBcont hnull F x hF hx)
        crossing hF he hentry hcross eta cost level z.1 z.2

/-- The actual deterministic-time long-run gain equals the explicit cycle
objective, without any expected-cycle or recurrence premise. -/
theorem gain_eq :
    CIRSwitchingControl.gain S level (fun _ => 0) eta cost hcost.le P = (g : EReal) :=
  (count_integrable_and_gain hBF hBmeas hBcont hnull F x hF hx hk crossing he hentry hcross
    eta cost level hcost).2.2

end Constructed
end ItoPort.PathCycleControl
