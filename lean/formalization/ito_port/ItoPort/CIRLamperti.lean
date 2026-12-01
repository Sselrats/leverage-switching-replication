import ItoPort.CIRLyapunovFormula
import ItoPort.CIRConstructedProcess
import ItoPort.AugmentedPastFactor
import ItoPort.AugmentedItoCell
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The actual positive CIR process in Lamperti coordinates

The square-root transform is used only on positive compact stopped ranges.
Its unbounded derivative at zero is never replaced by a global bounded-slope
hypothesis. The constant stochastic coefficient is identified in the original
predictable L² space and with the original Brownian increments.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.CIRLamperti
open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalization CIRExitTimes CIRLocalCoefficients
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

/-- The drift after the actual change of variable `Y = sqrt X`. -/
def drift (F y : ℝ) : ℝ := (2 * F - 1) / (4 * F * y) - y / 2

/-- The resulting additive-noise coefficient. -/
def noise (F : ℝ) : ℝ := 1 / Real.sqrt (2 * F)

theorem sqrt_first {y : ℝ} (hy : 0 < y) :
    deriv Real.sqrt y = 1 / (2 * Real.sqrt y) :=
  (Real.hasDerivAt_sqrt hy.ne').deriv

theorem sqrt_second {y : ℝ} (hy : 0 < y) :
    deriv (deriv Real.sqrt) y = -(1 / (4 * Real.sqrt y ^ 3)) := by
  have he : deriv Real.sqrt =ᶠ[𝓝 y] fun z => 1 / (2 * Real.sqrt z) := by
    filter_upwards [show ∀ᶠ z in 𝓝 y, 0 < z from isOpen_Ioi.mem_nhds hy] with z hz
    exact sqrt_first hz
  rw [he.deriv_eq]
  have hd := (hasDerivAt_const y (1 : ℝ)).div
    ((Real.hasDerivAt_sqrt hy.ne').const_mul 2)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hy).ne')
  change HasDerivAt (fun z => 1 / (2 * Real.sqrt z)) _ y at hd
  rw [hd.deriv]
  field_simp
  ring

theorem sqrt_C2 : ContDiffOn ℝ 2 Real.sqrt (Ioi 0) :=
  fun _ hy => (Real.contDiffAt_sqrt hy.ne').contDiffWithinAt

theorem sqrt_noise {F y : ℝ} (hF : 0 < F) (hy : 0 < y) :
    deriv Real.sqrt y * diffusion F y = noise F := by
  have hs : Real.sqrt (2 * y / F) =
      (2 * Real.sqrt y) / Real.sqrt (2 * F) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [div_pow, mul_pow, Real.sq_sqrt hy.le,
      Real.sq_sqrt (show 0 ≤ 2 * F from by positivity)]
    field_simp
  rw [sqrt_first hy, diffusion, hs, noise]
  field_simp

theorem sqrt_generator {F y : ℝ} (hF : 0 < F) (hy : 0 < y) :
    Switching.GeneratorIdentity.generator F Real.sqrt y = drift F (Real.sqrt y) := by
  rw [Switching.GeneratorIdentity.generator, sqrt_first hy, sqrt_second hy, drift]
  have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have he : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  field_simp
  rw [he]
  ring

theorem drift_continuousOn (F : ℝ) : ContinuousOn (drift F) (Ioi 0) := by
  by_cases hF : F = 0
  · subst F
    unfold drift
    simp only [ mul_zero, zero_mul, div_zero, zero_sub]
    fun_prop
  · intro y hy
    exact ((continuousAt_const.div
      (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero (mul_ne_zero (by norm_num) hF) hy.ne')).sub
      (continuousAt_id.div_const 2)).continuousWithinAt

theorem drift_strictAnti {F : ℝ} (hF : 1 / 2 < F) : StrictAntiOn (drift F) (Ioi 0) := by
  intro y hy z hz hyz
  have hFp : 0 < F := by linarith
  have hc : 0 < (2 * F - 1) / (4 * F) :=
    div_pos (by linarith) (by positivity)
  have hinv : 1 / z < 1 / y := one_div_lt_one_div_of_lt hy hyz
  have hm := mul_lt_mul_of_pos_left hinv hc
  simp only [drift]
  have he (v : ℝ) : (2 * F - 1) / (4 * F * v) =
      ((2 * F - 1) / (4 * F)) * (1 / v) := by ring
  rw [he y, he z]
  linarith

section ConstantNoise
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The actual elementary raw class of a constant coefficient on `(0,T]`. -/
def constantClass (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (c : ℝ) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  AugmentedPastFactor.stepClass T hBmeas (a := 0) bot_le le_rfl
    (fun _ => c) |c| (abs_nonneg c)

theorem constantClass_coe (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (c : ℝ) :
    ⇑(constantClass (μ := μ) T hBmeas c) =ᵐ[(timeMeasure_T T).prod μ] fun _ => c := by
  have hmem : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc (0 : ℝ≥0) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [AugmentedPastFactor.stepClass_ae_eq T hBmeas (a := 0) bot_le le_rfl
    (fun _ => c) |c| (abs_nonneg c) stronglyMeasurable_const (ae_of_all _ (fun _ => le_rfl)),
    hmem] with z hz hm
  exact hz.trans (indicator_of_mem hm _)

theorem constantClass_cell (T t : ℝ≥0) (ht : t ≤ T)
    (hBmeas : ∀ t, Measurable (B t)) (c : ℝ) :
    AugmentedItoCell.cellClass T 0 t hBmeas (constantClass (μ := μ) T hBmeas c) =
      AugmentedPastFactor.stepClass T hBmeas (a := 0) bot_le ht
        (fun _ => c) |c| (abs_nonneg c) := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  filter_upwards [AugmentedItoCell.cellClass_ae_eq_product T 0 t bot_le hBmeas
    (constantClass (μ := μ) T hBmeas c), constantClass_coe T hBmeas c,
    AugmentedPastFactor.stepClass_ae_eq T hBmeas (a := 0) bot_le ht (fun _ => c)
      |c| (abs_nonneg c) stronglyMeasurable_const (ae_of_all _ (fun _ => le_rfl))]
    with z hl hc hr
  rw [hl, hr]
  by_cases hz : z.1 ∈ Ioc (0 : ℝ≥0) t
  · simp only [indicator_of_mem hz, hc]
  · simp only [indicator_of_notMem hz]

theorem constant_noise_at (hB : IsPreBrownianReal B μ)
    (T t : ℝ≥0) (ht : t ≤ T) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t => B t ω) (c : ℝ) :
    (fun ω => itoContinuousMod T hBmeas (constantClass (μ := μ) T hBmeas c) t ω) =ᵐ[μ]
      fun ω => c * (B t ω - B 0 ω) := by
  have he := AugmentedPastFactor.itoIntegral_stepClass hB T hBmeas
    (a := 0) bot_le ht (fun _ => c) |c| (abs_nonneg c)
    stronglyMeasurable_const (ae_of_all _ (fun _ => le_rfl))
  rw [← constantClass_cell T t ht hBmeas c,
    AugmentedItoCell.itoIntegral_cellClass hB T 0 t bot_le ht hBmeas,
    itoProcessCLM_zero_time, sub_zero] at he
  exact (itoContinuousMod_modification hB T hBmeas hBcont _ ht).trans he

theorem constant_noise (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t => B t ω) (c : ℝ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      itoContinuousMod T hBmeas (constantClass (μ := μ) T hBmeas c) t ω =
        c * (B t ω - B 0 ω) := by
  have hl : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      itoContinuousMod T hBmeas (constantClass (μ := μ) T hBmeas c) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont
      (constantClass (μ := μ) T hBmeas c)] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
  have hr : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      c * (B t ω - B 0 ω)) :=
    ae_of_all _ (fun ω => continuous_const.mul
      (((hBcont ω).comp continuous_subtype_val).sub continuous_const))
  have he := indistinguishable_of_modification hl hr (fun t : Icc (0 : ℝ≥0) T =>
    constant_noise_at hB T t t.property.2 hBmeas hBcont c)
  filter_upwards [he] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩
end ConstantNoise

section Stopped
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBmeas : ∀ t, Measurable (B t)} {F a b x : ℝ}
  (S : AllTimeClippedSolution.GlobalSolution (μ := μ) hBmeas
    (clippedDrift a b) (clippedDiffusion F a b) x)
open CIRLyapunovFormula

theorem stopped_noise_coefficient (hF : 0 < F) (ha : 0 < a)
    (hx : x ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    deriv Real.sqrt (state S t ω) * diffusionCoefficient S t ω =
      CIRPredictable.stoppingMask (exitTime a b S.process) t ω * noise F := by
  rw [diffusionCoefficient, mul_left_comm, sqrt_noise hF (state_positive S ha hx t ω)]

theorem stopped_drift_coefficient (hF : 0 < F) (ha : 0 < a)
    (hx : x ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    deriv Real.sqrt (state S t ω) * driftCoefficient S t ω +
      (1 / 2 : ℝ) * iteratedDeriv 2 Real.sqrt (state S t ω) *
        diffusionCoefficient S t ω ^ 2 =
      CIRPredictable.stoppingMask (exitTime a b S.process) t ω *
        drift F (Real.sqrt (state S t ω)) := by
  have hp := state_positive S ha hx t ω
  have hd : iteratedDeriv 2 Real.sqrt = deriv (deriv Real.sqrt) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd, ← sqrt_generator hF hp]
  unfold driftCoefficient CIRStoppedMean.driftIntegrand diffusionCoefficient
    CIRPredictable.stoppingMask
  split_ifs
  · simp only [one_mul, diffusion]
    rw [Real.sq_sqrt (show 0 ≤ 2 * state S t ω / F from by positivity)]
    unfold Switching.GeneratorIdentity.generator state
    ring
  · simp

/-- The compact stopped square-root formula, with the actual Brownian stopped
increment rather than an unspecified martingale or stochastic integral. -/
theorem stopped_formula (hB : IsPreBrownianReal B μ)
    (hBcont : ∀ ω, Continuous fun t => B t ω)
    (hF : 0 < F) (ha : 0 < a) (hx : x ∈ Icc a b) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, Real.sqrt (state S T ω) = Real.sqrt x +
      (∫ s, CIRPredictable.stoppingMask (exitTime a b S.process) s ω *
        drift F (Real.sqrt (state S s ω)) ∂timeMeasure_T T) +
      noise F * (B (StoppingApproximation.cap T (exitTime a b S.process) ω) ω - B 0 ω) := by
  obtain ⟨ψ, hψ, he⟩ := CompactItoFormula.terminal_formula hB T hBmeas hBcont
    isOpen_Ioi sqrt_C2 (interval_subset_positive (b := b) ha)
    (state S) (driftCoefficient S) (diffusionCoefficient S) x
    (state_adapted S) (state_continuous S) (state_mem S hx)
    (driftCoefficient_adapted S) (driftCoefficient_leftContinuous S)
    (diffusionCoefficient_adapted S) (diffusionCoefficient_leftContinuous S)
    (show 0 ≤ 1 + |b| by positivity) (Real.sqrt_nonneg (2 * b / F))
    (fun t _ ω => driftCoefficient_abs_le S ha hx t ω)
    (fun t _ ω => diffusionCoefficient_abs_le S hF hx t ω)
    (state_equation S hB hBcont hF hx T)
  let hτ := exitTime_isStoppingTime a b S.adapted S.continuous
  let ψstop := AugmentedStoppedIntegrand.augStopLp T hBmeas
    (StoppingApproximation.cap T (exitTime a b S.process))
    (StoppingApproximation.cap_isStoppingTime _ T hτ)
    (constantClass (μ := μ) T hBmeas (noise F))
  have hψeq : ψ = ψstop := by
    apply Lp.ext
    apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
      (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    have htime : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc (0 : ℝ≥0) T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hψ, AugmentedStoppedIntegrand.coeFn_augStopLp T hBmeas
      (StoppingApproximation.cap T (exitTime a b S.process))
      (StoppingApproximation.cap_isStoppingTime _ T hτ)
      (constantClass (μ := μ) T hBmeas (noise F)),
      constantClass_coe T hBmeas (noise F), htime] with z hp hs hc ht
    rw [hp, hs, stopped_noise_coefficient S hF ha hx, hc]
    simp only [CIRPredictable.stoppingMask, StoppedIntegrandLimit.mask_eq_if,
      AugmentedStoppedProcess.le_cap_iff, ht.2, and_true]
  rw [hψeq] at he
  have hm := itoContinuousMod_modification hB T hBmeas hBcont ψstop (t := T) le_rfl
  rw [itoProcessCLM_terminal_eq] at hm
  filter_upwards [he, hm,
    AugmentedStoppedIto.integral_augStopLp_cap hB T hBmeas hBcont hτ
      (constantClass (μ := μ) T hBmeas (noise F)),
    constant_noise hB T hBmeas hBcont (noise F)] with ω he hm hs hc
  rw [state_zero S ω, hm, hs,
    hc _ (StoppingApproximation.cap_le T _ ω)] at he
  convert he using 2
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun s =>
    (stopped_drift_coefficient S hF ha hx s ω).symm))
end Stopped

section Actual
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
local notation "A" => CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx
local notation "S" => CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx
local notation "τ" => CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx
local notation "hbound" => CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx

/-- Removing the proved, unbounded positive compact exits gives the actual
Lamperti equation at each deterministic time. -/
theorem formula_at (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, Real.sqrt (X T ω) = Real.sqrt x +
      (∫ s, drift F (Real.sqrt (X s ω)) ∂timeMeasure_T T) +
      noise F * (B T ω - B 0 ω) := by
  have hl := ae_all_iff.mpr (fun n : ℕ => stopped_formula (S n) hB hBcont
    (lt_trans zero_lt_one hF) (lower_pos x n)
    ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩ T)
  filter_upwards [hl,
    CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hbound,
    CIRConstructedProcess.exits_unbounded_ae hB hBmeas hBcont F x hF hx]
    with ω hl hagree hexit
  obtain ⟨n, hn⟩ := hexit T
  have hpre (s : ℝ≥0) (hs : s ≤ T) : (s : WithTop ℝ≥0) ≤ τ n ω :=
    (WithTop.coe_le_coe.mpr hs).trans hn.le
  have hstate (s : ℝ≥0) (hs : s ≤ T) :
      CIRLyapunovFormula.state (S n) s ω = X s ω :=
    (CIRStoppedCoefficients.stoppedState_eq_before (hpre s hs)).trans
      (hagree n s (hpre s hs)).symm
  have hcap : StoppingApproximation.cap T (τ n) ω = T := by
    apply WithTop.coe_injective
    rw [StoppingApproximation.coe_cap, min_eq_right hn.le]
  have hd : (∫ s, CIRPredictable.stoppingMask (exitTime (lower x n) (upper x n)
      (S n).process) s ω * drift F (Real.sqrt (CIRLyapunovFormula.state (S n) s ω))
      ∂timeMeasure_T T) = ∫ s, drift F (Real.sqrt (X s ω)) ∂timeMeasure_T T := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ s ∂timeMeasure_T T, s ∈ Ioc (0 : ℝ≥0) T from
      ae_restrict_mem measurableSet_Ioc] with s hs
    have hm : CIRPredictable.stoppingMask (exitTime (lower x n) (upper x n)
        (S n).process) s ω = 1 := ite_eq_left (hpre s hs.2)
    rw [hm, one_mul, hstate s hs.2]
  change StoppingApproximation.cap T (exitTime (lower x n) (upper x n) (S n).process) ω = T at hcap
  have he := hl n
  rwa [hstate T le_rfl, hcap, hd] at he

theorem drift_path_continuous (ω : Ω) :
    Continuous (fun t : ℝ≥0 => drift F (Real.sqrt (X t ω))) :=
  (continuousOn_iff_continuous_domRestrict.1 (drift_continuousOn F)).comp
    ((Real.continuous_sqrt.comp ((A).continuous ω)).subtype_mk
      (fun t => Real.sqrt_pos.2 ((A).positive t ω)))

/-- The actual additive drift is integrable on each finite path interval. -/
theorem drift_path_integrable (T : ℝ≥0) (ω : Ω) :
    Integrable (fun t => drift F (Real.sqrt (X t ω))) (timeMeasure_T T) :=
  (drift_path_continuous hB hBmeas hBcont F x hF hx ω).continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem driftPrimitive_continuous (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ s, drift F (Real.sqrt (X s ω)) ∂timeMeasure_T t) := by
  have hc : Continuous (fun t : ℝ => drift F (Real.sqrt (X t.toNNReal ω))) :=
    (drift_path_continuous hB hBmeas hBcont F x hF hx ω).comp (by fun_prop)
  have hp := (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable (μ := volume) a b) 0).comp
    NNReal.continuous_coe
  convert hp using 1
  funext t
  simpa only [Real.toNNReal_coe, Function.comp_apply] using (CIRTimeBridge.intervalIntegral_eq t
    (fun s => drift F (Real.sqrt (X s.toNNReal ω)))).symm

/-- One probability-one event supports the Lamperti equation at every time.
In particular it can subsequently be evaluated at random times without
selecting a different exceptional set for each evaluation. -/
theorem formula :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, Real.sqrt (X t ω) = Real.sqrt x +
      (∫ s, drift F (Real.sqrt (X s ω)) ∂timeMeasure_T t) +
      noise F * (B t ω - B 0 ω) := by
  apply indistinguishable_of_modification
    (ae_of_all _ (fun ω => Real.continuous_sqrt.comp ((A).continuous ω)))
    (ae_of_all _ (fun ω => (continuous_const.add
      (driftPrimitive_continuous hB hBmeas hBcont F x hF hx ω)).add
      (continuous_const.mul ((hBcont ω).sub continuous_const))))
  exact formula_at hB hBmeas hBcont F x hF hx
end Actual

/-- Ordinary deterministic uniqueness for a positive additive-noise equation.
The common forcing cancels; the squared difference has nonpositive derivative.
No differentiability of the forcing, stochastic uniqueness theorem, or
Lipschitz estimate at the singular entrance is assumed. -/
theorem abs_sub_le_of_additive_equations {b Y Z W : ℝ → ℝ} {y₀ z₀ : ℝ}
    (hb : ContinuousOn b (Ioi 0)) (hanti : AntitoneOn b (Ioi 0))
    (hY : Continuous Y) (hZ : Continuous Z)
    (hYpos : ∀ t, 0 < Y t) (hZpos : ∀ t, 0 < Z t)
    (heY : ∀ t, 0 ≤ t → Y t = y₀ + (∫ s in 0..t, b (Y s)) + W t)
    (heZ : ∀ t, 0 ≤ t → Z t = z₀ + (∫ s in 0..t, b (Z s)) + W t)
    {t : ℝ} (ht : 0 ≤ t) : |Y t - Z t| ≤ |y₀ - z₀| := by
  have hcY : Continuous (fun s => b (Y s)) :=
    (continuousOn_iff_continuous_domRestrict.1 hb).comp (hY.subtype_mk hYpos)
  have hcZ : Continuous (fun s => b (Z s)) :=
    (continuousOn_iff_continuous_domRestrict.1 hb).comp (hZ.subtype_mk hZpos)
  have he (s : ℝ) (hs : 0 ≤ s) : Y s - Z s =
      (y₀ - z₀) + ∫ r in 0..s, (b (Y r) - b (Z r)) := by
    rw [intervalIntegral.integral_sub (hcY.intervalIntegrable _ _) (hcZ.intervalIntegrable _ _),
      heY s hs, heZ s hs]
    ring
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r => Y r - Z r)
      (b (Y s) - b (Z s)) s := by
    have hc := hcY.sub hcZ
    have hp := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    apply (hp.const_add (y₀ - z₀)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with r hr
    exact he r hr.le
  have hsquare (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun r => (Y r - Z r) ^ 2)
        (2 * (Y s - Z s) * (b (Y s) - b (Z s))) s := by
    convert (hd s hs).pow 2 using 1
    norm_num
  have hnonpos (s : ℝ) (hs : 0 < s) :
      deriv (fun r => (Y r - Z r) ^ 2) s ≤ 0 := by
    rw [(hsquare s hs).deriv]
    by_cases hle : Y s ≤ Z s
    · have hb' := hanti (hYpos s) (hZpos s) hle
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have hb' := hanti (hZpos s) (hYpos s) (le_of_not_ge hle)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have ham : AntitoneOn (fun s => (Y s - Z s) ^ 2) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) ((hY.sub hZ).pow 2).continuousOn
    · intro s hs
      exact (hsquare s (by simpa only [interior_Ici, mem_Ioi] using hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      exact hnonpos s (by simpa only [interior_Ici, mem_Ioi] using hs)
  have hz : Y 0 - Z 0 = y₀ - z₀ := by simpa using he 0 le_rfl
  have hle := ham (show (0 : ℝ) ∈ Ici 0 from by simp) ht ht
  change (Y t - Z t) ^ 2 ≤ (Y 0 - Z 0) ^ 2 at hle
  rw [hz] at hle
  exact sq_le_sq.mp hle

theorem eq_of_additive_equations {b Y Z W : ℝ → ℝ} {y₀ : ℝ}
    (hb : ContinuousOn b (Ioi 0)) (hanti : AntitoneOn b (Ioi 0))
    (hY : Continuous Y) (hZ : Continuous Z)
    (hYpos : ∀ t, 0 < Y t) (hZpos : ∀ t, 0 < Z t)
    (heY : ∀ t, 0 ≤ t → Y t = y₀ + (∫ s in 0..t, b (Y s)) + W t)
    (heZ : ∀ t, 0 ≤ t → Z t = y₀ + (∫ s in 0..t, b (Z s)) + W t)
    {t : ℝ} (ht : 0 ≤ t) : Y t = Z t := by
  have h := abs_sub_le_of_additive_equations hb hanti hY hZ hYpos hZpos heY heZ ht
  simpa only [sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] using h

/-- The positive Lamperti equation has pathwise uniqueness for the CIR
parameters; continuity and an actual integral equation suffice. -/
theorem positive_path_contraction {F : ℝ} (hF : 1 / 2 < F)
    {Y Z W : ℝ≥0 → ℝ} {y₀ z₀ : ℝ}
    (hY : Continuous Y) (hZ : Continuous Z)
    (hYpos : ∀ t, 0 < Y t) (hZpos : ∀ t, 0 < Z t)
    (heY : ∀ t, Y t = y₀ + (∫ s, drift F (Y s) ∂timeMeasure_T t) + W t)
    (heZ : ∀ t, Z t = z₀ + (∫ s, drift F (Z s) ∂timeMeasure_T t) + W t) : ∀ t, |Y t - Z t| ≤ |y₀ - z₀| := by
  have hreal (t : ℝ) (ht : 0 ≤ t) : |Y t.toNNReal - Z t.toNNReal| ≤ |y₀ - z₀| := by
    apply abs_sub_le_of_additive_equations (b := drift F) (W := fun s => W s.toNNReal) (y₀ := y₀) (z₀ := z₀)
      (drift_continuousOn F) (drift_strictAnti hF).antitoneOn
      (hY.comp (by fun_prop)) (hZ.comp (by fun_prop))
      (fun s => hYpos s.toNNReal) (fun s => hZpos s.toNNReal) _ _ ht
    · intro s hs
      simp only [Function.comp_apply]
      rw [heY s.toNNReal]
      congr 2
      simpa only [Real.coe_toNNReal s hs, Real.toNNReal_coe] using
        (CIRTimeBridge.intervalIntegral_eq s.toNNReal (fun r => drift F (Y r.toNNReal))).symm
    · intro s hs
      simp only [Function.comp_apply]
      rw [heZ s.toNNReal]
      congr 2
      simpa only [Real.coe_toNNReal s hs, Real.toNNReal_coe] using
        (CIRTimeBridge.intervalIntegral_eq s.toNNReal (fun r => drift F (Z r.toNNReal))).symm
  intro t
  simpa only [Real.toNNReal_coe] using hreal t t.coe_nonneg

theorem positive_path_unique {F : ℝ} (hF : 1 / 2 < F)
    {Y Z W : ℝ≥0 → ℝ} {y₀ : ℝ}
    (hY : Continuous Y) (hZ : Continuous Z)
    (hYpos : ∀ t, 0 < Y t) (hZpos : ∀ t, 0 < Z t)
    (heY : ∀ t, Y t = y₀ + (∫ s, drift F (Y s) ∂timeMeasure_T t) + W t)
    (heZ : ∀ t, Z t = y₀ + (∫ s, drift F (Z s) ∂timeMeasure_T t) + W t) : Y = Z := by
  have hreal (t : ℝ) (ht : 0 ≤ t) : Y t.toNNReal = Z t.toNNReal := by
    apply eq_of_additive_equations (b := drift F) (W := fun s => W s.toNNReal) (y₀ := y₀)
      (drift_continuousOn F) (drift_strictAnti hF).antitoneOn
      (hY.comp (by fun_prop)) (hZ.comp (by fun_prop))
      (fun s => hYpos s.toNNReal) (fun s => hZpos s.toNNReal) _ _ ht
    · intro s hs
      simp only [Function.comp_apply]
      rw [heY s.toNNReal]
      congr 2
      simpa only [Real.coe_toNNReal s hs, Real.toNNReal_coe] using
        (CIRTimeBridge.intervalIntegral_eq s.toNNReal (fun r => drift F (Y r.toNNReal))).symm
    · intro s hs
      simp only [Function.comp_apply]
      rw [heZ s.toNNReal]
      congr 2
      simpa only [Real.coe_toNNReal s hs, Real.toNNReal_coe] using
        (CIRTimeBridge.intervalIntegral_eq s.toNNReal (fun r => drift F (Z r.toNNReal))).symm
  funext t
  simpa only [Real.toNNReal_coe] using hreal t t.coe_nonneg

end ItoPort.CIRLamperti

