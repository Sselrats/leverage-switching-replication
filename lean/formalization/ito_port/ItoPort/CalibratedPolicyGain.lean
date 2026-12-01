import ItoPort.CIRSwitchingControl
import ItoPort.CalibratedSwitchingLimit
import ItoPort.SwitchingTelescoping
import ItoPort.FiniteSwitchingIto

/-!
# Expected gain of an actual calibrated switching policy

Finite-index expected Itô identities first give a uniform bound on capped
switch counts using only absolute generator growth. No calibration of the
truncated holding regions is assumed. After removing the index truncation,
the full policy's holding equality identifies its expected reward.

The first adapter retains the finite-index expected Itô identity explicitly.
Its other inputs concern the actual indexed jumps, the actual full holding
process, and ordinary bias regularity. State moments and integrability are
fields proved by `CIRConstructedProcess.construct`; no expected count or
long-run gain is assumed.
-/

noncomputable section
namespace ItoPort.CalibratedPolicyGain

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label]
  [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)}
  {F x : ℝ} (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  {𝓕 : Filtration ℝ≥0 mΩ} {initialLabel : Label}
  (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initialLabel)

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
private theorem policy_path :
    ∀ᵐ ω ∂μ, Monotone (fun n : ℕ => p.times (n + 1) ω) ∧
      SwitchingCount.NoAccumulation p.times ω :=
  p.ordered.and p.no_accumulation

omit [Fintype Label] [MeasurableSingletonClass Label] in
/-- Every retained actual intervention contributes its specified cost.
Time-zero and coincident interventions are still counted individually. -/
theorem truncatedJumpSum_eq_count (u : Label → ℝ → ℝ) {cost : ℝ}
    (hjump : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels S.process u n ω = cost)
    (m : ℕ) (T : ℝ≥0) :
    SwitchingTelescoping.truncatedJumpSum p.times p.labels S.process u m T =ᵐ[μ]
      fun ω => cost * (SwitchingCount.truncatedCount p.times m T ω : ℝ) := by
  classical
  filter_upwards [hjump] with ω hω
  unfold SwitchingTelescoping.truncatedJumpSum SwitchingCount.truncatedCount
  calc
    _ = ∑ _n ∈ SwitchingCount.truncatedEvents p.times m T ω, cost := by
      apply Finset.sum_congr rfl
      intro n hn
      have he := (SwitchingCount.mem_truncatedEvents p.times m T ω n).mp hn
      exact hω n he.1 (he.2.2.trans_lt (WithTop.coe_lt_top T))
    _ = _ := by simp [mul_comm]

/-- Count integrability comes from the actual finite-index expected identity
and absolute growth bounds, before any full-policy holding calibration is used. -/
theorem count_integrable_and_bias_identity
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hL : ∀ i, Measurable (L i)) {K C cost : ℝ} (hcost : 0 < cost)
    (huBound : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|))
    (hLBound : ∀ i y, 0 < y → |L i y| ≤ C * (1 + |y|))
    (hjump : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels S.process u n ω = cost)
    (T : ℝ≥0)
    (hfinite : ∀ m : ℕ,
      (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω)
          (S.process T ω) ∂μ) - u initialLabel x =
        (∫ ω, CalibratedSwitchingLimit.timeIntegral L
          (SwitchingLabel.truncatedProcess p.times p.labels m) S.process T ω ∂μ) +
        ∫ ω, SwitchingTelescoping.truncatedJumpSum p.times p.labels S.process u m T ω ∂μ) :
    Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ ∧
      cost * (∫ ω, (SwitchingCount.count p.times T ω : ℝ) ∂μ) =
        (∫ ω, u (p.process T ω) (S.process T ω) ∂μ) - u initialLabel x -
        ∫ ω, CalibratedSwitchingLimit.timeIntegral L p.process S.process T ω ∂μ := by
  have hid (m : ℕ) :
      cost * (∫ ω, (SwitchingCount.truncatedCount p.times m T ω : ℝ) ∂μ) =
        (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω)
          (S.process T ω) ∂μ) - u initialLabel x -
        (∫ ω, CalibratedSwitchingLimit.timeIntegral L
          (SwitchingLabel.truncatedProcess p.times p.labels m) S.process T ω ∂μ) - 0 := by
    have hj := integral_congr_ae (truncatedJumpSum_eq_count S p u hjump m T)
    rw [integral_const_mul] at hj
    linarith [hfinite m]
  simpa only [sub_zero, CIRSwitchingControl.Policy.process] using
    CalibratedSwitchingLimit.count_integrable_and_identity_of_calibration
      p.times (policy_path p) p.labels p.times_measurable p.labels_measurable
      S.process S.measurable S.positive T (S.integrable T) (S.integrable_prod T)
      u L hu hL hcost huBound hLBound (u initialLabel x) 0 hid

/-- Genuine product integrability permits the full-policy holding equality
to be integrated. The truncated policy is absent from this hypothesis. -/
theorem integral_generator_add_reward
    (L : Label → ℝ → ℝ) (hL : ∀ i, Measurable (L i)) {C : ℝ}
    (hLBound : ∀ i y, 0 < y → |L i y| ≤ C * (1 + |y|))
    (level fee : Label → ℝ) (eta g : ℝ) (T : ℝ≥0)
    (hholding : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2) (S.process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process S.process z.1 z.2 = g) :
    (∫ ω, CalibratedSwitchingLimit.timeIntegral L p.process S.process T ω ∂μ) +
      (∫ ω, SwitchingRewardIntegrability.runningReward level fee eta
        p.process S.process T ω ∂μ) = g * (T : ℝ) := by
  have hLP := CalibratedSwitchingLimit.selected_integrable L hL
    p.process_measurable S.measurable (S.integrable_prod T)
    (fun i z => hLBound i (S.process z.1 z.2) (S.positive z.1 z.2))
  have hRP := SwitchingRewardIntegrability.rewardRate_integrable_prod level fee eta
    p.process_measurable S.measurable T (S.integrable_prod T)
  change Integrable (fun z : ℝ≥0 × Ω => L (p.process z.1 z.2)
    (S.process z.1 z.2)) ((timeMeasure_T T).prod μ) at hLP
  change Integrable (fun z : ℝ≥0 × Ω =>
    SwitchingRewardIntegrability.rewardRate level fee eta p.process S.process z.1 z.2)
    ((timeMeasure_T T).prod μ) at hRP
  have hLint :
      (∫ ω, CalibratedSwitchingLimit.timeIntegral L p.process S.process T ω ∂μ) =
        ∫ z : ℝ≥0 × Ω, L (p.process z.1 z.2) (S.process z.1 z.2)
          ∂(timeMeasure_T T).prod μ :=
    (integral_prod_symm _ hLP).symm
  rw [hLint, SwitchingRewardIntegrability.integral_runningReward level fee eta
    p.process_measurable S.measurable T (S.integrable_prod T), ← integral_add hLP hRP,
    integral_congr_ae hholding]
  rw [integral_prod _ (integrable_const _)]
  simp [integral_const, Measure.real_def, timeMeasure_T, timeMeasure_Ioc, mul_comm]

/-- The actual extended expected payoff has this finite real value once
count integrability has been proved. -/
theorem finiteGain_eq_of_bias_identity
    (u L : Label → ℝ → ℝ) (hL : ∀ i, Measurable (L i)) {C : ℝ}
    (hLBound : ∀ i y, 0 < y → |L i y| ≤ C * (1 + |y|))
    (level fee : Label → ℝ) (eta g cost : ℝ) (hcost : 0 ≤ cost) (T : ℝ≥0)
    (hN : Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ)
    (hid : cost * (∫ ω, (SwitchingCount.count p.times T ω : ℝ) ∂μ) =
      (∫ ω, u (p.process T ω) (S.process T ω) ∂μ) - u initialLabel x -
        ∫ ω, CalibratedSwitchingLimit.timeIntegral L p.process S.process T ω ∂μ)
    (hholding : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2) (S.process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process S.process z.1 z.2 = g) :
    CIRSwitchingControl.finiteGain S level fee eta cost hcost p T =
      ((g * (T : ℝ) + u initialLabel x -
        ∫ ω, u (p.process T ω) (S.process T ω) ∂μ : ℝ) : EReal) := by
  rw [CIRSwitchingControl.finiteGain_eq_integral S level fee eta cost hcost p T hN,
    integral_sub
      (SwitchingRewardIntegrability.runningReward_integrable level fee eta
        p.process_measurable S.measurable T (S.integrable_prod T))
      (hN.const_mul cost), integral_const_mul]
  congr 1
  have hc := integral_generator_add_reward S p L hL hLBound level fee eta g T hholding
  linarith

/-- Bounded first derivatives yield the vanishing terminal correction using
the actual CIR solution's proved uniform first moment. -/
theorem bias_boundary_tendsto_zero
    (u : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ K) :
    Tendsto (fun t : ℝ => (u initialLabel x -
      ∫ ω, u (p.process t.toNNReal ω) (S.process t.toNNReal ω) ∂μ) / t)
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hg⟩ := CIRConstructedMean.finite_family_linear_growth u hdiff hslope
  apply Switching.ExpectedBiasBoundary.expected_boundary_tendsto_zero
    (X := fun t : ℝ => S.process t.toNNReal) (C := max 1 x) hK
    (fun t _ => S.integrable t.toNNReal) ?_ ?_ ?_ (u initialLabel x)
  · intro t _
    exact (CalibratedSwitchingLimit.selected_measurable u hu
      (p.process_measurable.comp measurable_prodMk_left)
      (S.measurable.comp measurable_prodMk_left)).aestronglyMeasurable
  · intro t _
    exact ae_of_all _ (fun ω => hg _ _ (S.positive t.toNNReal ω))
  · intro t _
    have he : (fun ω => S.process t.toNNReal ω) = fun ω => |S.process t.toNNReal ω| :=
      funext (fun ω => (abs_of_pos (S.positive t.toNNReal ω)).symm)
    rw [he]
    exact S.uniform_abs_mean t.toNNReal

/-- Actual full-policy calibration implies its expected-average gain tends
to the calibrated constant. The finite expected Itô identities are explicit
here; neither expected-count integrability nor truncated holding calibration
is an input. -/
theorem gain_eq_of_finite_ito
    (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ K)
    (hL : ∀ i, Measurable (L i)) {C : ℝ}
    (hLBound : ∀ i y, 0 < y → |L i y| ≤ C * (1 + |y|))
    (level fee : Label → ℝ) (eta g cost : ℝ) (hcost : 0 < cost)
    (hjump : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels S.process u n ω = cost)
    (hfinite : ∀ T : ℝ≥0, ∀ m : ℕ,
      (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω)
          (S.process T ω) ∂μ) - u initialLabel x =
        (∫ ω, CalibratedSwitchingLimit.timeIntegral L
          (SwitchingLabel.truncatedProcess p.times p.labels m) S.process T ω ∂μ) +
        ∫ ω, SwitchingTelescoping.truncatedJumpSum p.times p.labels S.process u m T ω ∂μ)
    (hholding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2) (S.process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process S.process z.1 z.2 = g) :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level fee eta cost hcost.le p t.toNNReal /
          (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S level fee eta cost hcost.le p = (g : EReal) := by
  obtain ⟨K, _, hg⟩ := CIRConstructedMean.finite_family_linear_growth u hdiff hslope
  have hgu : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|) := by
    intro i y hy
    simpa only [abs_of_pos hy] using hg i y hy
  have hcount (T : ℝ≥0) :=
    count_integrable_and_bias_identity S p u L hu hL hcost hgu hLBound hjump T (hfinite T)
  have hgain (T : ℝ≥0) :=
    finiteGain_eq_of_bias_identity S p u L hL hLBound level fee eta g cost hcost.le T
      (hcount T).1 (hcount T).2 (hholding T)
  have hb := bias_boundary_tendsto_zero S p u hu hdiff hslope
  have hreal : Tendsto (fun t : ℝ =>
      (g * (t.toNNReal : ℝ) + u initialLabel x -
        ∫ ω, u (p.process t.toNNReal ω) (S.process t.toNNReal ω) ∂μ) / t)
      atTop (𝓝 g) := by
    have hl := (tendsto_const_nhds (x := g)).add hb
    simp only [add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.coe_toNNReal t ht.le]
    field_simp [ne_of_gt ht]
    ring
  have he : Tendsto (fun t : ℝ =>
      CIRSwitchingControl.finiteGain S level fee eta cost hcost.le p t.toNNReal /
        (t : EReal)) atTop (𝓝 (g : EReal)) := by
    have hc := EReal.tendsto_coe.mpr hreal
    apply hc.congr
    intro t
    rw [hgain, EReal.coe_div]
  exact ⟨fun T => (hcount T).1, he, he.liminf_eq⟩

omit [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label] in
/-- The finite-index expected identity is supplied by the proved switching
Itô theorem. Generator product L¹ and the initial bias L¹ are derived from
the actual CIR state rather than required as output-shaped hypotheses. -/
theorem finite_expected_identity_of_modewise_formula
    {n : ℕ} {i0 : Fin (n + 1)}
    (q : CIRSwitchingControl.Policy (μ := μ) 𝓕 i0)
    (u L : Fin (n + 1) → ℝ → ℝ)
    (hL : ∀ i, Measurable (L i)) {C : ℝ}
    (hLBound : ∀ i y, 0 < y → |L i y| ≤ C * (1 + |y|))
    (M : Fin (n + 1) → ℝ≥0 → Ω → ℝ)
    (hM : ∀ i, Martingale (M i) 𝓕 μ)
    (hMcont : ∀ i ω, Continuous (fun t => M i t ω)) (T : ℝ≥0)
    (hformula : ∀ᵐ ω ∂μ, ∀ i t, t ≤ T →
      u i (S.process t ω) = u i (S.process 0 ω) +
        (∫ s, L i (S.process s ω) ∂timeMeasure_T t) + M i t ω) (m : ℕ) :
    Integrable (SwitchingTelescoping.truncatedJumpSum q.times q.labels S.process u m T) μ ∧
      (∫ ω, u (SwitchingLabel.truncatedProcess q.times q.labels m T ω)
          (S.process T ω) ∂μ) - u i0 x =
        (∫ ω, CalibratedSwitchingLimit.timeIntegral L
          (SwitchingLabel.truncatedProcess q.times q.labels m) S.process T ω ∂μ) +
        ∫ ω, SwitchingTelescoping.truncatedJumpSum q.times q.labels S.process u m T ω ∂μ := by
  have hinit (i : Fin (n + 1)) : Integrable (fun ω => u i (S.process 0 ω)) μ := by
    simpa only [S.initial] using (integrable_const (u i x) : Integrable (fun _ : Ω => u i x) μ)
  have hLP (i : Fin (n + 1)) :
      Integrable (fun z : ℝ≥0 × Ω => L i (S.process z.1 z.2))
        ((timeMeasure_T T).prod μ) :=
    CalibratedSwitchingLimit.selected_integrable L hL (α := fun _ => i)
      measurable_const S.measurable (S.integrable_prod T)
      (fun j z => hLBound j (S.process z.1 z.2) (S.positive z.1 z.2))
  have he := FiniteSwitchingIto.expected_identity q.times q.labels q.stopping
    q.initial_measurable q.label_measurable (policy_path q) S.process u L M hM hMcont
    T hinit hLP hformula m
  simpa only [q.initial_label, S.initial, integral_const, probReal_univ, one_smul] using he

omit [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label] in
/-- Common-event modewise formulas with genuine continuous martingales
give the actual calibrated policy gain. The noise may use a different
finite-horizon martingale for each `T`; an infinite-horizon L² integral
is not assumed. In particular no finite-policy expected identity is assumed. -/
theorem gain_eq_of_modewise_formula
    {n : ℕ} {i0 : Fin (n + 1)}
    (q : CIRSwitchingControl.Policy (μ := μ) 𝓕 i0)
    (u L : Fin (n + 1) → ℝ → ℝ) (hu : ∀ i, Measurable (u i))
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ K)
    (hL : ∀ i, Measurable (L i)) {C : ℝ}
    (hLBound : ∀ i y, 0 < y → |L i y| ≤ C * (1 + |y|))
    (M : ℝ≥0 → Fin (n + 1) → ℝ≥0 → Ω → ℝ)
    (hM : ∀ T i, Martingale (M T i) 𝓕 μ)
    (hMcont : ∀ T i ω, Continuous (fun t => M T i t ω))
    (hformula : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ, ∀ i t, t ≤ T →
      u i (S.process t ω) = u i (S.process 0 ω) +
        (∫ s, L i (S.process s ω) ∂timeMeasure_T t) + M T i t ω)
    (level fee : Fin (n + 1) → ℝ) (eta g cost : ℝ) (hcost : 0 < cost)
    (hjump : ∀ᵐ ω ∂μ, ∀ j : ℕ, 1 ≤ j → q.times j ω < ⊤ →
      SwitchingTelescoping.switchJump q.times q.labels S.process u j ω = cost)
    (hholding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (q.process z.1 z.2) (S.process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta q.process S.process z.1 z.2 = g) :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count q.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ =>
        CIRSwitchingControl.finiteGain S level fee eta cost hcost.le q t.toNNReal /
          (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S level fee eta cost hcost.le q = (g : EReal) :=
  gain_eq_of_finite_ito S q u L hu hdiff hslope hL hLBound level fee eta g cost hcost hjump
    (fun T m => (finite_expected_identity_of_modewise_formula S q u L hL hLBound
      (M T) (hM T) (hMcont T) T (hformula T) m).2) hholding

end ItoPort.CalibratedPolicyGain
