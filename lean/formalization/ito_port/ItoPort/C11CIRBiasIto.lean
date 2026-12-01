import ItoPort.C11CompactIto
import ItoPort.CIRNullOccupation
import ItoPort.CIRBiasIto

/-! # Actual generalized CIR Itô for positive-domain C¹,¹ biases

This module applies the proved Steklov limit formula to the actual stopped
clipping family, then removes its genuine unbounded exit times. The literal
CIR generator is used throughout. Local second-derivative bounds are derived
from locally Lipschitz first derivatives; no finite contact set or global
second-derivative/generator growth bound is imposed. The localization/noise
arguments reuse the already proved raw-class APIs of `CIRBiasIto`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.C11CIRBiasIto
open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalization CIRExitTimes CIRLocalCoefficients
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open CIRBiasIto (rawClass localClass rawClass_coe localClass_coe local_noise_eq noise_restrict)
open scoped NNReal ENNReal Topology

/-- Totalized real derivatives are Borel measurable, including exceptional
points where the classical second derivative does not exist. -/
theorem generator_measurable (F : ℝ) (f : ℝ → ℝ) :
    Measurable (Switching.GeneratorIdentity.generator F f) :=
  ((measurable_const.sub measurable_id).mul (measurable_deriv f)).add
    ((measurable_id.div_const F).mul (measurable_deriv (deriv f)))

/-- C¹,¹ gives an actual finite bound on the literal generator on each
positive compact interval, including points with totalized second derivative. -/
theorem generator_bounded_on_compact {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv f))
    (F : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc a b,
      |Switching.GeneratorIdentity.generator F f y| ≤ C := by
  have hs : Icc (a / 2) (b + 1) ⊆ Ioi (0 : ℝ) := by
    intro y hy
    exact (half_pos ha).trans_le hy.1
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (hlip.mono hs)
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (((hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hs).abs)
  let M := max K 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨(1 + |b|) * M + (|b| / |F|) * L, by positivity, ?_⟩
  intro y hy
  have hyp : 0 < y := ha.trans_le hy.1
  have hyb : |y| ≤ |b| := by rw [abs_of_pos hyp, abs_of_pos (hyp.trans_le hy.2)]; exact hy.2
  have hfirst : |deriv f y| ≤ M := (hK (mem_image_of_mem _ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).trans (le_max_left _ _)
  have hsecond : |deriv (deriv f) y| ≤ L := by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitzOn
      (Icc_mem_nhds (by linarith [hy.1] : a / 2 < y) (by linarith [hy.2] : y < b + 1)) hL
  have hcoef : |1 - y| ≤ 1 + |b| := (abs_sub _ _).trans (by simpa only [abs_one] using add_le_add_right hyb 1)
  unfold Switching.GeneratorIdentity.generator
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_div]
  exact add_le_add (mul_le_mul hcoef hfirst (abs_nonneg _) (by positivity))
    (mul_le_mul (div_le_div_of_nonneg_right hyb (abs_nonneg _)) hsecond
      (abs_nonneg _) (by positivity))

/-- Along every continuous positive real-time path the literal generator is
locally integrable. This is a pathwise statement, not an expected-growth premise. -/
theorem generator_intervalIntegrable {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv f)) (F : ℝ)
    {Y : ℝ → ℝ} (hY : Continuous Y) (hpos : ∀ t, 0 < Y t) (a b : ℝ) :
    IntervalIntegrable (fun t => Switching.GeneratorIdentity.generator F f (Y t)) volume a b := by
  obtain ⟨l, hl, hmin⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hY.continuousOn
  obtain ⟨u, hu, hmax⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hY.continuousOn
  obtain ⟨C, hC, hbound⟩ := generator_bounded_on_compact hf hlip F (hpos l) (Y u)
  apply (intervalIntegrable_const (c := C)).mono_fun'
    ((generator_measurable F f).comp hY.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  simpa only [Real.norm_eq_abs, Function.comp_def] using hbound (Y t)
    ⟨hmin (uIoc_subset_uIcc ht), hmax (uIoc_subset_uIcc ht)⟩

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
variable {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
  (hlip : LocallyLipschitzOn (Ioi 0) (deriv f))
  {K : ℝ} (hK : 0 ≤ K) (hfbound : ∀ y, 0 < y → |deriv f y| ≤ K)

include hf hlip

/-- The actual compact stopped CIR solution satisfies generalized Itô. -/
theorem local_formula (T : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂μ, f (CIRLyapunovFormula.state (S n) T ω) = f x +
      (∫ s, deriv f (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.driftCoefficient (S n) s ω +
        (1 / 2 : ℝ) * deriv (deriv f) (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.diffusionCoefficient (S n) s ω ^ 2 ∂timeMeasure_T T) +
      itoContinuousMod T hBmeas
        (localClass hB hBmeas hBcont F x hF hx hf hK hfbound T n) T ω := by
  have hFp : 0 < F := lt_trans zero_lt_one hF
  have ha := lower_pos x n
  have hi : x ∈ Icc (lower x n) (upper x n) :=
    ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩
  have hnull : ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ z ∂(timeMeasure_T T).prod μ,
        CIRLyapunovFormula.diffusionCoefficient (S n) z.1 z.2 ≠ 0 →
          CIRLyapunovFormula.state (S n) z.1 z.2 ∉ N := by
    intro N hN
    exact CIRNullOccupation.stopped_ae_property_of_diffusion_ne_zero (S n)
      hB hBcont hFp ha hi T (p := fun y => y ∉ N)
        (by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hN)
  obtain ⟨ψ, hψ, he⟩ := C11CompactIto.terminal_formula hB T hBmeas hBcont
    hf hlip ha (hi.1.trans hi.2)
    (CIRLyapunovFormula.state (S n)) (CIRLyapunovFormula.driftCoefficient (S n))
    (CIRLyapunovFormula.diffusionCoefficient (S n)) x
    (CIRLyapunovFormula.state_adapted (S n)) (CIRLyapunovFormula.state_continuous (S n))
    (CIRLyapunovFormula.state_mem (S n) hi)
    (CIRLyapunovFormula.driftCoefficient_adapted (S n))
    (CIRLyapunovFormula.driftCoefficient_leftContinuous (S n))
    (CIRLyapunovFormula.diffusionCoefficient_adapted (S n))
    (CIRLyapunovFormula.diffusionCoefficient_leftContinuous (S n))
    (show 0 ≤ 1 + |upper x n| by positivity) (Real.sqrt_nonneg (2 * upper x n / F))
    (fun t _ ω => CIRLyapunovFormula.driftCoefficient_abs_le (S n) ha hi t ω)
    (fun t _ ω => CIRLyapunovFormula.diffusionCoefficient_abs_le (S n) hFp hi t ω)
    (CIRLyapunovFormula.state_equation (S n) hB hBcont hFp hi T) hnull
  have hψeq : ψ = localClass hB hBmeas hBcont F x hF hx hf hK hfbound T n := by
    apply Lp.ext
    apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
      (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    exact hψ.trans (localClass_coe hB hBmeas hBcont F x hF hx hf hK hfbound T n).symm
  rw [hψeq] at he
  simpa only [CIRLyapunovFormula.state_zero] using he

/-- Removing the actual exits gives the actual terminal bias formula. -/
theorem terminal_formula (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, f (X T ω) = f x +
      (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T T) +
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) T ω := by
  have hl := ae_all_iff.mpr (fun n : ℕ =>
    local_formula hB hBmeas hBcont F x hF hx hf hlip hK hfbound T n)
  have hn := ae_all_iff.mpr (fun n : ℕ =>
    local_noise_eq hB hBmeas hBcont F x hF hx hf hK hfbound T n)
  filter_upwards [hl, hn,
    CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hbound,
    CIRConstructedProcess.exits_unbounded_ae hB hBmeas hBcont F x hF hx]
      with ω hlocal hnoise hagree hexit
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
  have hd : (∫ s, deriv f (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.driftCoefficient (S n) s ω +
        (1 / 2 : ℝ) * deriv (deriv f)
          (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.diffusionCoefficient (S n) s ω ^ 2 ∂timeMeasure_T T) =
      ∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T T := by
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ s ∂timeMeasure_T T,
      s ∈ Ioc (0 : ℝ≥0) T from ae_restrict_mem measurableSet_Ioc] with s ht
    have hm : CIRPredictable.stoppingMask
        (exitTime (lower x n) (upper x n) (S n).process) s ω = 1 := by
      change (if (s : WithTop ℝ≥0) ≤ τ n ω then (1 : ℝ) else 0) = 1
      exact ite_eq_left (hpre s ht.2)
    have hβ : CIRLyapunovFormula.driftCoefficient (S n) s ω = 1 - X s ω := by
      change CIRPredictable.stoppingMask
        (exitTime (lower x n) (upper x n) (S n).process) s ω *
        (1 - CIRLyapunovFormula.state (S n) s ω) = _
      rw [hm, one_mul, hstate s ht.2]
    have hσ : CIRLyapunovFormula.diffusionCoefficient (S n) s ω = diffusion F (X s ω) := by
      unfold CIRLyapunovFormula.diffusionCoefficient
      rw [hm, one_mul, hstate s ht.2]
    have hsq : diffusion F (X s ω) ^ 2 = 2 * X s ω / F :=
      Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) ((A).positive s ω).le)
        (lt_trans zero_lt_one hF).le)
    rw [hstate s ht.2, hβ, hσ, hsq]
    simp only [Switching.GeneratorIdentity.generator]
    ring
  have he := hlocal n
  rw [hstate T le_rfl, hd, hnoise n T le_rfl, hcap] at he
  exact he


/-- The actual literal generator primitive is continuous on every path. -/
theorem generatorPrimitive_continuous (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ s, Switching.GeneratorIdentity.generator F f (X s ω)
      ∂timeMeasure_T t) := by
  have hXr : Continuous (fun s : ℝ => X s.toNNReal ω) :=
    ((A).continuous ω).comp (by fun_prop)
  have hint (a b : ℝ) : IntervalIntegrable
      (fun s : ℝ => Switching.GeneratorIdentity.generator F f (X s.toNNReal ω)) volume a b :=
    generator_intervalIntegrable hf hlip F hXr (fun s => (A).positive _ ω) a b
  have hc := (intervalIntegral.continuous_primitive hint 0).comp NNReal.continuous_coe
  convert hc using 1
  funext t
  change (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T t) =
    ∫ s in 0..(t : ℝ), Switching.GeneratorIdentity.generator F f (X s.toNNReal ω)
  simpa only [Real.toNNReal_coe] using
    (CIRTimeBridge.intervalIntegral_eq t
      (fun s => Switching.GeneratorIdentity.generator F f (X s.toNNReal ω))).symm

/-- Each actual generator time integral is an L¹ integral. -/
theorem generator_path_integrable (T : ℝ≥0) (ω : Ω) :
    Integrable (fun s => Switching.GeneratorIdentity.generator F f (X s ω))
      (timeMeasure_T T) := by
  have hXr : Continuous (fun s : ℝ => X s.toNNReal ω) :=
    ((A).continuous ω).comp (by fun_prop)
  have hi := (generator_intervalIntegrable hf hlip F hXr
    (fun s => (A).positive _ ω) 0 T).1
  have he := (CIRTimeBridge.integrable_time_iff T
    (fun s => Switching.GeneratorIdentity.generator F f (X s.toNNReal ω))).mp hi
  simpa only [Real.toNNReal_coe] using he

/-- A fixed-time formula uses the same actual raw class on a larger horizon. -/
theorem formula_at (T t : ℝ≥0) (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, f (X t ω) = f x +
      (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω := by
  filter_upwards [terminal_formula hB hBmeas hBcont F x hF hx hf hlip hK hfbound t,
    noise_restrict hB hBmeas hBcont F x hF hx hf hK hfbound t T ht] with ω he hn
  rwa [hn t le_rfl] at he

/-- The actual generalized bias formula holds simultaneously for every
horizon time, permitting evaluation at random switching times. -/
theorem formula (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → f (X t ω) = f x +
      (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω := by
  have hfc (ω : Ω) : Continuous (fun t : ℝ≥0 => f (X t ω)) :=
    (continuousOn_iff_continuous_domRestrict.1 hf.continuousOn).comp
      (((A).continuous ω).subtype_mk (fun t => (A).positive t ω))
  have hl : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => f (X t ω)) :=
    ae_of_all _ (fun ω => (hfc ω).comp continuous_subtype_val)
  have hr : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      f x + (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T t) +
        itoContinuousMod T hBmeas
          (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont
      (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)] with ω hm
    exact (continuous_const.add
      ((generatorPrimitive_continuous hB hBmeas hBcont F x hF hx hf hlip ω).comp
        continuous_subtype_val)).add
      (hm.comp_continuous continuous_subtype_val (fun t => t.property))
  have he := indistinguishable_of_modification hl hr
    (fun t : Icc (0 : ℝ≥0) T =>
      formula_at hB hBmeas hBcont F x hF hx hf hlip hK hfbound T t t.property.2)
  filter_upwards [he] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩


/-- At the horizon, the noise is the actual terminal Itô CLM output. -/
theorem terminal_formula_clm (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, f (X T ω) = f x +
      (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T T) +
      itoIntegralCLM_T hB T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) ω := by
  have hm := itoContinuousMod_modification hB T hBmeas hBcont
    (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) (t := T) le_rfl
  rw [MathFin.ItoIntegralProcessGeneral.itoProcessCLM_terminal_eq hB T hBmeas] at hm
  filter_upwards [terminal_formula hB hBmeas hBcont F x hF hx hf hlip hK hfbound T, hm] with ω he hm
  rwa [hm] at he


/-- The actual formula admits an everywhere continuous martingale noise in
any supplied Brownian filtration containing the ambient measurable null sets.
The representative is frozen beyond the horizon and the formula is common
across all horizon times, so random switching evaluations are legitimate. -/
theorem exists_filtered_formula (T : ℝ≥0) {𝓕 : Filtration ℝ≥0 mΩ}
    (hBF : IsFilteredPreBrownian B 𝓕 μ)
    (hnull : MathFin.ItoLocalMartingale.nullsAlg mΩ μ ≤ 𝓕 0) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous fun t => M t ω) ∧ Martingale M 𝓕 μ ∧
      (∀ t, M t =ᵐ[μ]
        (MathFin.ItoIntegralProcessGeneral.itoProcessCLM hB T t hBmeas
          (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) : Ω → ℝ)) ∧
      (∀ t ω, M t ω = M (min t T) ω) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → f (X t ω) = f x +
        (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T t) + M t ω) := by
  obtain ⟨M, hMc, hMm, hMmod, hMfreeze, hMeq⟩ :=
    FilteredItoMartingale.exists_continuous_martingale_modification hBF T hBmeas hBcont
      hnull (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)
  refine ⟨M, hMc, hMm, hMmod, hMfreeze, ?_⟩
  filter_upwards [formula hB hBmeas hBcont F x hF hx hf hlip hK hfbound T,
    hMeq] with ω he hm t ht
  rw [hm t ht]
  exact he t ht

include hK hfbound

omit hlip in
/-- Bounded positive-state slopes make terminal biases genuinely integrable. -/
theorem terminal_bias_integrable (T : ℝ≥0) :
    Integrable (fun ω => f (X T ω)) μ := by
  obtain ⟨C, _, hb⟩ := CIRConstructedMean.finite_family_linear_growth (fun _ : Unit => f)
    (fun _ y hy => ((hf y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))
    (fun _ => ⟨K, hK, hfbound⟩)
  have hXm : Measurable (X T) := (A).measurable.comp measurable_prodMk_left
  have hm := (continuousOn_iff_continuous_domRestrict.1 hf.continuousOn).measurable.comp
    (hXm.subtype_mk (p := fun y : ℝ => y ∈ Ioi 0) (h := fun ω => (A).positive T ω))
  apply Switching.ExpectedBiasBoundary.integrable_of_linear_growth ((A).integrable T)
    hm.aestronglyMeasurable
  exact ae_of_all _ (fun ω => hb () _ ((A).positive T ω))

/-- The signed time integral is L¹ because it equals the actual integrable
terminal difference minus the genuine centered L² stochastic integral. -/
theorem generator_integral_integrable (T : ℝ≥0) :
    Integrable (fun ω => ∫ s, Switching.GeneratorIdentity.generator F f (X s ω)
      ∂timeMeasure_T T) μ := by
  have hi := ((terminal_bias_integrable hB hBmeas hBcont F x hF hx hf hK hfbound T).sub
    (integrable_const (f x))).sub
      ((CIRBiasIto.terminal_integrable_and_centered hB hBmeas hBcont F x hF hx hf hK hfbound T).1)
  apply hi.congr
  filter_upwards [terminal_formula_clm hB hBmeas hBcont F x hF hx hf hlip hK hfbound T]
    with ω hω
  simp only [Pi.sub_apply]
  linarith

end ItoPort.C11CIRBiasIto
