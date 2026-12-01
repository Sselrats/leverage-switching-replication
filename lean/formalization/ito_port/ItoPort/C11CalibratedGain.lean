import ItoPort.C11Verification
import ItoPort.CalibratedPolicyGain

/-! # Calibrated policies with genuinely integrable mode generators

The domination used to remove switch-index truncation is the finite sum of
actual absolute mode rates. It is product-integrable by generalized CIR Itô
and one-sided Fubini, without a pointwise global absolute generator bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.C11CalibratedGain
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open CalibratedSwitchingLimit
open scoped NNReal ENNReal Topology BigOperators

section Selected
variable {A Label : Type*} [MeasurableSpace A] {ν : Measure A}
  [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  (f : Label → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
  {X : A → ℝ} (hX : Measurable X)
  (hI : ∀ i, Integrable (fun z => f i (X z)) ν)

include hf hX hI

omit hf hX [MeasurableSpace Label] [MeasurableSingletonClass Label] in
/-- The actual finite family supplies an integrable dominator. -/
theorem dominator_integrable : Integrable (fun z => ∑ i, |f i (X z)|) ν := by
  exact integrable_finsetSum _ (fun i _ => (hI i).abs)

theorem selected_integrable {α : A → Label} (hα : Measurable α) :
    Integrable (fun z => f (α z) (X z)) ν := by
  classical
  apply (dominator_integrable f hI).mono'
    (CalibratedSwitchingLimit.selected_measurable f hf hα hX).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |f i (X z)|)
      (fun i _ => abs_nonneg (f i (X z))) (Finset.mem_univ (α z)))

theorem selected_integral_abs_le {α : A → Label} (hα : Measurable α) :
    |∫ z, f (α z) (X z) ∂ν| ≤ ∫ z, ∑ i, |f i (X z)| ∂ν := by
  classical
  apply abs_integral_le_integral_abs.trans
  exact integral_mono (selected_integrable f hf hX hI hα).abs
    (dominator_integrable f hI)
    (fun z => Finset.single_le_sum (f := fun i => |f i (X z)|)
      (fun i _ => abs_nonneg (f i (X z))) (Finset.mem_univ (α z)))

theorem selected_integral_tendsto {α : ℕ → A → Label} {β : A → Label}
    (hα : ∀ m, Measurable (α m))
    (heq : ∀ᵐ z ∂ν, ∀ᶠ m in atTop, α m z = β z) :
    Tendsto (fun m => ∫ z, f (α m z) (X z) ∂ν) atTop
      (𝓝 (∫ z, f (β z) (X z) ∂ν)) := by
  classical
  apply tendsto_integral_of_dominated_convergence (fun z => ∑ i, |f i (X z)|)
    (fun m => (CalibratedSwitchingLimit.selected_measurable f hf (hα m) hX).aestronglyMeasurable)
    (dominator_integrable f hI)
  · exact fun m => ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i => |f i (X z)|)
        (fun i _ => abs_nonneg (f i (X z))) (Finset.mem_univ (α m z)))
  · filter_upwards [heq] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with m hm
    rw [hm]
end Selected

section Policy
variable {Ω Label : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSpace Label] [MeasurableSingletonClass Label]
  {B : ℝ≥0 → Ω → ℝ} {hBmeas : ∀ t, Measurable (B t)} {F x : ℝ}
  (S : CIRConstructedProcess.Solution (μ := μ) hBmeas F x)
  {𝓕 : Filtration ℝ≥0 mΩ} {initial : Label}
  (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
  (u L : Label → ℝ → ℝ) (hu : ∀ i, Measurable (u i)) (hL : ∀ i, Measurable (L i))
  (hLI : ∀ T i, Integrable (fun z : ℝ≥0 × Ω => L i ((S).process z.1 z.2))
    ((timeMeasure_T T).prod μ))

omit [IsProbabilityMeasure μ] [Fintype Label] [MeasurableSingletonClass Label] in
private theorem policy_path : ∀ᵐ ω ∂μ,
    Monotone (fun n : ℕ => p.times (n + 1) ω) ∧ SwitchingCount.NoAccumulation p.times ω :=
  p.ordered.and p.no_accumulation

omit [Fintype Label] [MeasurableSingletonClass Label] in
/-- Fubini and actual prefix equality identify truncated expected rates. -/
theorem truncated_integral_eq_prefix (T : ℝ≥0) (m : ℕ)
    (hI : Integrable (fun z : ℝ≥0 × Ω =>
      L (SwitchingLabel.truncatedProcess p.times p.labels m z.1 z.2)
        ((S).process z.1 z.2)) ((timeMeasure_T T).prod μ)) :
    (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess p.times p.labels m)
      (S).process T ω ∂μ) =
      ∫ z : ℝ≥0 × Ω, L (prefixProcess p.times p.labels m z.1 z.2)
        ((S).process z.1 z.2) ∂(timeMeasure_T T).prod μ := by
  have he : (∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess p.times p.labels m)
      (S).process T ω ∂μ) =
      ∫ z : ℝ≥0 × Ω, L (SwitchingLabel.truncatedProcess p.times p.labels m z.1 z.2)
        ((S).process z.1 z.2) ∂(timeMeasure_T T).prod μ := (integral_prod_symm _ hI).symm
  rw [he]
  apply integral_congr_ae
  filter_upwards [truncatedProcess_ae_eq_prefix_prod p.times (policy_path p) p.labels m T] with z hz
  change SwitchingLabel.truncatedProcess p.times p.labels m z.1 z.2 =
    prefixProcess p.times p.labels m z.1 z.2 at hz
  rw [hz]

include hu hL hLI in
/-- A calibrated finite-index identity supplies a genuine full expected count
and its limiting identity using only integrable mode rates. -/
theorem count_integrable_and_identity {K cost : ℝ} (hc : 0 < cost)
    (huBound : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|))
    (hfinite : StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels (S).process u L)
    (hjump : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels (S).process u n ω = cost)
    (T : ℝ≥0) :
    Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ ∧
      cost * (∫ ω, (SwitchingCount.count p.times T ω : ℝ) ∂μ) =
        (∫ ω, u (p.process T ω) ((S).process T ω) ∂μ) - u initial x -
        ∫ ω, timeIntegral L p.process (S).process T ω ∂μ := by
  classical
  have hid m : cost * (∫ ω, (SwitchingCount.truncatedCount p.times m T ω : ℝ) ∂μ) =
      (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω)
        ((S).process T ω) ∂μ) - u initial x -
        ∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess p.times p.labels m) (S).process T ω ∂μ := by
    have hj := integral_congr_ae (CalibratedPolicyGain.truncatedJumpSum_eq_count S p u hjump m T)
    rw [integral_const_mul] at hj
    have hi := hfinite.identity T m
    simp only [p.initial_label, S.initial, integral_const, probReal_univ, one_smul] at hi
    linarith
  let D : ℝ≥0 × Ω → ℝ := fun z => ∑ i, |L i ((S).process z.1 z.2)|
  have he m := truncated_integral_eq_prefix S p L T m (hfinite.rate_integrable T m)
  have hg m : |∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess p.times p.labels m)
      (S).process T ω ∂μ| ≤ ∫ z, D z ∂(timeMeasure_T T).prod μ := by
    rw [he m]
    exact selected_integral_abs_le L hL S.measurable (hLI T)
      (measurable_prefixProcess p.times p.labels p.times_measurable p.labels_measurable m)
  let C := ((∫ ω, K * (1 + |(S).process T ω|) ∂μ) + |u initial x| +
    (∫ z, D z ∂(timeMeasure_T T).prod μ)) / cost
  have hb m : (∫ ω, (SwitchingCount.truncatedCount p.times m T ω : ℝ) ∂μ) ≤ C := by
    have ht := truncated_terminal_integral_abs_le p.times (policy_path p) p.labels
      p.times_measurable p.labels_measurable (S).process S.measurable S.positive T
      (S.integrable T) u hu huBound m
    apply (le_div_iff₀ hc).mpr
    have ht' := (le_abs_self _).trans ht
    have hg' := (neg_le_abs _).trans (hg m)
    nlinarith [hid m, neg_le_abs (u initial x)]
  obtain ⟨hNI, _, hcount⟩ := count_integrable_and_truncated_integral_tendsto
    p.times (policy_path p) p.times_measurable T hb
  refine ⟨hNI, ?_⟩
  have hterm := terminal_integral_tendsto p.times (policy_path p) p.labels
    p.times_measurable p.labels_measurable (S).process S.measurable S.positive T
    (S.integrable T) u hu huBound
  have hrate := selected_integral_tendsto L hL S.measurable (hLI T)
    (measurable_prefixProcess p.times p.labels p.times_measurable p.labels_measurable)
    (ae_of_all _ (fun z : ℝ≥0 × Ω => prefixProcess_eventually_eq p.times p.labels z.1 z.2))
  have hfullI := selected_integrable L hL S.measurable (hLI T) p.process_measurable
  have hfull : (∫ ω, timeIntegral L p.process (S).process T ω ∂μ) =
      ∫ z : ℝ≥0 × Ω, L (p.process z.1 z.2) ((S).process z.1 z.2) ∂(timeMeasure_T T).prod μ :=
    (integral_prod_symm _ hfullI).symm
  have hrate' : Tendsto (fun m => ∫ ω,
      timeIntegral L (SwitchingLabel.truncatedProcess p.times p.labels m) (S).process T ω ∂μ)
      atTop (𝓝 (∫ ω, timeIntegral L p.process (S).process T ω ∂μ)) := by
    rw [hfull]
    simpa only [he, CIRSwitchingControl.Policy.process, Function.uncurry] using hrate
  have hleft := hcount.const_mul cost
  have hright := (hterm.sub (tendsto_const_nhds (x := u initial x))).sub hrate'
  have heq : (fun m => cost * (∫ ω, (SwitchingCount.truncatedCount p.times m T ω : ℝ) ∂μ)) =
      fun m => (∫ ω, u (SwitchingLabel.truncatedProcess p.times p.labels m T ω)
        ((S).process T ω) ∂μ) - u initial x -
        ∫ ω, timeIntegral L (SwitchingLabel.truncatedProcess p.times p.labels m) (S).process T ω ∂μ :=
    funext hid
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright


include hu hL hLI in
/-- Genuine integrable mode rates suffice for actual calibrated gain and
count L¹. No global absolute growth estimate on those rates is required. -/
theorem gain_eq_of_integrable_rates
    (hdiff : ∀ i y, 0 < y → DifferentiableAt ℝ (u i) y)
    (hslope : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ K)
    (level fee : Label → ℝ) (eta g cost : ℝ) (hc : 0 < cost)
    (hfinite : StochasticVerificationLimit.FiniteIdentity (μ := μ) p.times p.labels (S).process u L)
    (hjump : ∀ᵐ ω ∂μ, ∀ n : ℕ, 1 ≤ n → p.times n ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels (S).process u n ω = cost)
    (hholding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process (S).process z.1 z.2 = g) :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc.le p t.toNNReal /
        (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S level fee eta cost hc.le p = (g : EReal) := by
  obtain ⟨K, _, hg⟩ := CIRConstructedMean.finite_family_linear_growth u hdiff hslope
  have hgu : ∀ i y, 0 < y → |u i y| ≤ K * (1 + |y|) := by
    intro i y hy
    simpa only [abs_of_pos hy] using hg i y hy
  have hcount T := count_integrable_and_identity S p u L hu hL hLI hc hgu hfinite hjump T
  have hcal T : (∫ ω, timeIntegral L p.process (S).process T ω ∂μ) +
      (∫ ω, SwitchingRewardIntegrability.runningReward level fee eta p.process (S).process T ω ∂μ) =
      g * (T : ℝ) := by
    have hLP := selected_integrable L hL S.measurable (hLI T) p.process_measurable
    change Integrable (fun z : ℝ≥0 × Ω => L (p.process z.1 z.2) ((S).process z.1 z.2))
      ((timeMeasure_T T).prod μ) at hLP
    have hRP := SwitchingRewardIntegrability.rewardRate_integrable_prod level fee eta
      p.process_measurable S.measurable T (S.integrable_prod T)
    change Integrable (fun z : ℝ≥0 × Ω =>
      SwitchingRewardIntegrability.rewardRate level fee eta p.process (S).process z.1 z.2)
      ((timeMeasure_T T).prod μ) at hRP
    have hLint : (∫ ω, timeIntegral L p.process (S).process T ω ∂μ) =
        ∫ z : ℝ≥0 × Ω, L (p.process z.1 z.2) ((S).process z.1 z.2)
          ∂(timeMeasure_T T).prod μ := (integral_prod_symm _ hLP).symm
    rw [hLint,
      SwitchingRewardIntegrability.integral_runningReward level fee eta p.process_measurable
        S.measurable T (S.integrable_prod T), ← integral_add hLP hRP,
      integral_congr_ae (hholding T), integral_prod _ (integrable_const _)]
    simp [integral_const, Measure.real_def, timeMeasure_T, timeMeasure_Ioc, mul_comm]
  have hgain T : CIRSwitchingControl.finiteGain S level fee eta cost hc.le p T =
      ((g * (T : ℝ) + u initial x -
        ∫ ω, u (p.process T ω) ((S).process T ω) ∂μ : ℝ) : EReal) := by
    rw [CIRSwitchingControl.finiteGain_eq_integral S level fee eta cost hc.le p T (hcount T).1,
      integral_sub (SwitchingRewardIntegrability.runningReward_integrable level fee eta
        p.process_measurable S.measurable T (S.integrable_prod T))
        ((hcount T).1.const_mul cost), integral_const_mul]
    congr 1
    linarith [(hcount T).2, hcal T]
  have hb := CalibratedPolicyGain.bias_boundary_tendsto_zero S p u hu hdiff hslope
  have hreal : Tendsto (fun t : ℝ =>
      (g * (t.toNNReal : ℝ) + u initial x -
        ∫ ω, u (p.process t.toNNReal ω) ((S).process t.toNNReal ω) ∂μ) / t) atTop (𝓝 g) := by
    have hl := (tendsto_const_nhds (x := g)).add hb
    simp only [add_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.coe_toNNReal t ht.le]
    field_simp [ne_of_gt ht]
    ring
  have he : Tendsto (fun t : ℝ =>
      CIRSwitchingControl.finiteGain S level fee eta cost hc.le p t.toNNReal / (t : EReal))
      atTop (𝓝 (g : EReal)) := by
    apply (EReal.tendsto_coe.mpr hreal).congr
    intro t
    rw [hgain, EReal.coe_div]
  exact ⟨fun T => (hcount T).1, he, he.liminf_eq⟩
end Policy

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hBF : IsFilteredPreBrownian B 𝓕 μ)
  (hBmeas : ∀ t, Measurable (B t)) (hBcont : ∀ ω, Continuous fun t => B t ω)
  (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x) {n : ℕ}
  (u : Fin (n + 1) → ℝ → ℝ)
  (hf : ∀ i, ContDiffOn ℝ 1 (u i) (Ioi 0))
  (hlip : ∀ i, LocallyLipschitzOn (Ioi 0) (deriv (u i)))
  (hslope : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (u i) y| ≤ K)
  (level fee : Fin (n + 1) → ℝ) (eta g : ℝ)
  (hgen : ∀ i, ∀ᵐ y ∂volume.restrict (Ioi 0),
    Switching.GeneratorIdentity.generator F (u i) y +
      Switching.OccupationPremium.reward level fee id eta i y ≤ g)
local notation "S" => CIRConstructedProcess.construct hBF.toIsPreBrownianReal hBmeas hBcont F x hF hx
local notation "L" => fun i => Switching.GeneratorIdentity.generator F (u i)

include hf hlip hslope hgen hnull in
theorem gain_eq_of_measurable (hu : ∀ i, Measurable (u i)) {cost : ℝ} (hc : 0 < cost)
    {initial : Fin (n + 1)} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hjump : ∀ᵐ ω ∂μ, ∀ m : ℕ, 1 ≤ m → p.times m ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels (S).process u m ω = cost)
    (hholding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process (S).process z.1 z.2 = g) :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc.le p t.toNNReal /
        (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S level fee eta cost hc.le p = (g : EReal) := by
  exact gain_eq_of_integrable_rates S p u L hu (fun i => C11CIRBiasIto.generator_measurable F (u i))
    (C11Verification.generator_integrable_prod hBF hBmeas hBcont F x hF hx
      u hf hlip hslope level fee eta g hgen)
    (fun i y hy => ((hf i y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))
    hslope level fee eta g cost hc
    (C11Verification.finiteIdentity hBF hBmeas hBcont hnull F x hF hx
      u hf hlip hslope level fee eta g hgen p) hjump hholding

include hf hlip hslope hgen hnull in
/-- Any actual calibrated admissible policy attains the bias constant for
the full positive-domain C¹,¹ class. In particular, a regenerative policy
satisfying these holding and jump equalities needs no additional expected
count hypothesis. -/
theorem gain_eq {cost : ℝ} (hc : 0 < cost)
    {initial : Fin (n + 1)} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hjump : ∀ᵐ ω ∂μ, ∀ m : ℕ, 1 ≤ m → p.times m ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels (S).process u m ω = cost)
    (hholding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process (S).process z.1 z.2 = g) :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain S level fee eta cost hc.le p t.toNNReal /
        (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain S level fee eta cost hc.le p = (g : EReal) := by
  let v := fun i => C11Verification.positiveVersion (u i)
  have hvf i := C11Verification.positiveVersion_first (hf i)
  have hvl i := C11Verification.positiveVersion_localLip (hlip i)
  have hvs i : ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 < y → |deriv (v i) y| ≤ K := by
    obtain ⟨K, hK, hb⟩ := hslope i
    exact ⟨K, hK, fun y hy => by
      simpa only [v, C11Verification.positiveVersion_deriv _ hy] using hb y hy⟩
  have hvg i : ∀ᵐ y ∂volume.restrict (Ioi 0),
      Switching.GeneratorIdentity.generator F (v i) y +
        Switching.OccupationPremium.reward level fee id eta i y ≤ g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hgen i] with y hy hg
    simpa only [v, C11Verification.positiveVersion_generator F (u i) hy] using hg
  apply gain_eq_of_measurable hBF hBmeas hBcont hnull F x hF hx v hvf hvl hvs
    level fee eta g hvg (fun i => C11Verification.positiveVersion_measurable (hf i).continuousOn)
    hc p
  · filter_upwards [hjump] with ω hω m hm hfinite
    simpa only [SwitchingTelescoping.switchJump, v,
      C11Verification.positiveVersion_eq ((S).positive _ ω)] using hω m hm hfinite
  · intro T
    filter_upwards [hholding T] with z hz
    simpa only [v, C11Verification.positiveVersion_generator F _ ((S).positive z.1 z.2)] using hz

include hf hlip hslope hgen hnull in
/-- The calibrated policy is optimal in the full original admissible class. -/
theorem attains_value {cost : ℝ} (hc : 0 < cost)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost)
    {initial : Fin (n + 1)} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hjump : ∀ᵐ ω ∂μ, ∀ m : ℕ, 1 ≤ m → p.times m ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels (S).process u m ω = cost)
    (hholding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2) ((S).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process (S).process z.1 z.2 = g) :
    CIRSwitchingControl.value S level fee eta cost hc.le 𝓕 initial = (g : EReal) := by
  apply le_antisymm
    (C11Verification.value_le hBF hBmeas hBcont hnull F x hF hx u hf hlip hslope
      level fee eta g hgen hc hstrip initial)
  rw [← (gain_eq hBF hBmeas hBcont hnull F x hF hx u hf hlip hslope
    level fee eta g hgen hc p hjump hholding).2.2]
  exact CIRSwitchingControl.gain_le_value S level fee eta cost hc.le p


include hf hlip hslope hgen hnull in
/-- Public same-filtration almost-everywhere continuous-driver form of both
verification and calibrated attainment. -/
theorem actual_attainment
    (hcont : ∀ᵐ ω ∂μ, Continuous fun t => B t ω) {cost : ℝ} (hc : 0 < cost)
    (hstrip : ∀ i j y, 0 < y → u j y - u i y ≤ cost)
    {initial : Fin (n + 1)} (p : CIRSwitchingControl.Policy (μ := μ) 𝓕 initial)
    (hjump : ∀ᵐ ω ∂μ, ∀ m : ℕ, 1 ≤ m → p.times m ω < ⊤ →
      SwitchingTelescoping.switchJump p.times p.labels
        (ActualCIRControl.solution hBF hcont hnull F x hF hx).process u m ω = cost)
    (hholding : ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      L (p.process z.1 z.2)
        ((ActualCIRControl.solution hBF hcont hnull F x hF hx).process z.1 z.2) +
        SwitchingRewardIntegrability.rewardRate level fee eta p.process
          (ActualCIRControl.solution hBF hcont hnull F x hF hx).process z.1 z.2 = g) :
    (∀ T : ℝ≥0, Integrable (fun ω => (SwitchingCount.count p.times T ω : ℝ)) μ) ∧
      Tendsto (fun t : ℝ => CIRSwitchingControl.finiteGain
        (ActualCIRControl.solution hBF hcont hnull F x hF hx)
        level fee eta cost hc.le p t.toNNReal / (t : EReal)) atTop (𝓝 (g : EReal)) ∧
      CIRSwitchingControl.gain (ActualCIRControl.solution hBF hcont hnull F x hF hx)
        level fee eta cost hc.le p = (g : EReal) ∧
      CIRSwitchingControl.value (ActualCIRControl.solution hBF hcont hnull F x hF hx)
        level fee eta cost hc.le 𝓕 initial = (g : EReal) := by
  obtain ⟨hN, hlim, hgain⟩ := gain_eq (ActualCIRControl.driver_filtered hBF hcont hnull)
    (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
    F x hF hx u hf hlip hslope level fee eta g hgen hc p hjump hholding
  exact ⟨hN, hlim, hgain,
    attains_value (ActualCIRControl.driver_filtered hBF hcont hnull)
      (ActualCIRControl.driver_measurable hBF) ActualCIRControl.driver_continuous hnull
      F x hF hx u hf hlip hslope level fee eta g hgen hc hstrip p hjump hholding⟩
end Actual

end ItoPort.C11CalibratedGain
