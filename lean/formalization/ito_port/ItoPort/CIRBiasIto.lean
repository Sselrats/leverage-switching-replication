import ItoPort.CIRConstructedProcess
import ItoPort.CIRSingletonOccupation
import ItoPort.HorizonRestriction
import ItoPort.CIRBiasRegularity
import ItoPort.PiecewiseItoFormula
import ItoPort.FilteredItoMartingale

/-!
# Actual finite-contact bias Itô formula for the constructed positive CIR process

The coefficient below is the literal product of the bias derivative and the
CIR square-root coefficient. Its predictability uses continuity only on the
positive half-line, and its L² membership follows from the proved first moments.
Stopping identifies the resulting raw class and continuous Itô process with
those of the actual compact stopped clipping family. The proved piecewise
Itô formula applies there with actual zero contact occupation. Unbounded exits
then give the unclipped formula, and continuity gives one event for every time
on a finite horizon. The literal paper generator agrees with the zero-contact
representative in all time integrals. An actual continuous martingale version
in the supplied Brownian filtration is also provided. No occupation, nonlinear
Itô, Lyapunov-bound, or martingale conclusion is assumed.
-/

noncomputable section
namespace ItoPort.CIRBiasIto

open MeasureTheory ProbabilityTheory Filter Set
open CIRLocalization CIRExitTimes CIRLocalCoefficients
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand
open scoped NNReal ENNReal Topology

/-- A generator representative with the explicit value zero at the finite contacts. -/
def generator (F : ℝ) (f : ℝ → ℝ) (D : Finset ℝ) (y : ℝ) : ℝ := by
  classical
  exact if y ∈ D then 0 else Switching.GeneratorIdentity.generator F f y

@[simp] theorem generator_eq {F : ℝ} {f : ℝ → ℝ} {D : Finset ℝ} {y : ℝ}
    (hy : y ∉ D) : generator F f D y = Switching.GeneratorIdentity.generator F f y := by
  simp only [generator, ite_eq_right hy]

/-- The positive-state generator is measurable despite the finite contacts. -/
theorem generator_comp_measurable {α : Type*} [MeasurableSpace α]
    {F : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (D : Finset ℝ) (hf2 : ContDiffOn ℝ 2 f (Ioi 0 \ (D : Set ℝ)))
    {Y : α → ℝ} (hY : Measurable Y) (hYpos : ∀ z, 0 < Y z) :
    Measurable (fun z => generator F f D (Y z)) := by
  classical
  have hd : Measurable (fun z => deriv f (Y z)) :=
    (continuousOn_iff_continuous_domRestrict.1
      (hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))).measurable.comp
      (hY.subtype_mk (p := fun y : ℝ => y ∈ Ioi 0) (h := hYpos))
  have hs := (PiecewiseItoFormula.secondCoefficient_measurable isOpen_Ioi D hf2).comp hY
  have hm : Measurable (fun z => if Y z ∈ D then (0 : ℝ) else
      (1 - Y z) * deriv f (Y z) + Y z / F *
        PiecewiseItoFormula.secondCoefficient f (Ioi 0) D (Y z)) :=
    Measurable.ite (D.measurableSet.preimage hY) measurable_const
      (((measurable_const.sub hY).mul hd).add ((hY.div_const F).mul hs))
  convert hm using 1
  funext z
  by_cases hz : Y z ∈ D
  · simp only [generator, hz, ite_true]
  · rw [generator_eq hz, ite_eq_right hz,
      PiecewiseItoFormula.secondCoefficient_eq f (Ioi 0) D (hYpos z)]
    simp only [PiecewiseTaylor.secondDerivative, ite_eq_right hz,
      Switching.GeneratorIdentity.generator, iteratedDeriv_succ, iteratedDeriv_zero]

/-- The zero-contact representative inherits the off-contact growth estimate. -/
theorem generator_abs_le {F C : ℝ} {f : ℝ → ℝ} {D : Finset ℝ}
    (hC : 0 ≤ C)
    (hgen : ∀ y, 0 < y → y ∉ D →
      |Switching.GeneratorIdentity.generator F f y| ≤ C * (1 + y))
    {y : ℝ} (hy : 0 < y) : |generator F f D y| ≤ C * (1 + y) := by
  classical
  by_cases hd : y ∈ D
  · simp only [generator, ite_eq_left hd, abs_zero]
    positivity
  · simpa only [generator_eq hd] using hgen y hy hd

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t => B t ω)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)

local notation "A" => CIRConstructedProcess.construct hB hBmeas hBcont F x hF hx
local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x hF hx
local notation "S" => CIRGlobalClippingFamily.solution hB hBmeas hBcont F x hF hx
local notation "τ" => CIRGlobalClippingFamily.exit hB hBmeas hBcont F x hF hx
local notation "hτ" => CIRGlobalClippingFamily.exit_isStoppingTime hB hBmeas hBcont F x hF hx
local notation "hbound" => CIRLyapunovFormula.stoppedLyapunovBound hB hBmeas hBcont F x hF hx

variable {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
  {K : ℝ} (hK : 0 ≤ K) (hfbound : ∀ y, 0 < y → |deriv f y| ≤ K)

include hf

/-- Positive-range composition does not require a derivative extension at zero. -/
theorem derivative_predictable :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
      (fun t ω => deriv f (X t ω)) := by
  have hc := hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hp := CIRPredictable.state_stronglyPredictable (A).adapted (A).continuous
  exact ((continuousOn_iff_continuous_domRestrict.1 hc).measurable.comp
    (hp.measurable.subtype_mk (p := fun y : ℝ => y ∈ Ioi 0)
      (h := fun z => (A).positive z.1 z.2))).stronglyMeasurable

/-- The actual bias diffusion coefficient is predictable. -/
theorem coefficient_predictable :
    IsStronglyPredictable (augFiltration (μ := μ) hBmeas)
      (fun t ω => deriv f (X t ω) * diffusion F (X t ω)) :=
  (derivative_predictable hB hBmeas hBcont F x hF hx hf).mul
    (CIRPredictable.sqrtCoefficient_stronglyPredictable F
      (CIRPredictable.state_stronglyPredictable (A).adapted (A).continuous))

include hK hfbound

/-- Bounded first derivative and the actual CIR first moments imply L². -/
theorem coefficient_memLp (T : ℝ≥0) :
    MemLp (fun z : ℝ≥0 × Ω => deriv f (X z.1 z.2) * diffusion F (X z.1 z.2)) 2
      ((timeMeasure_T T).prod μ) := by
  exact CIRIntegrandL2.memLp_integrand (F := F) (K := K)
    (H := fun z : ℝ≥0 × Ω => deriv f (X z.1 z.2)) («X» := Function.uncurry X)
    (lt_trans zero_lt_one hF) hK ((A).integrable_prod T)
    (CIRPredictable.stronglyMeasurable_uncurry
      (derivative_predictable hB hBmeas hBcont F x hF hx hf)).aestronglyMeasurable
    (ae_of_all _ (fun z => ((A).positive z.1 z.2).le))
    (ae_of_all _ (fun z => hfbound _ ((A).positive z.1 z.2)))

/-- The genuine finite-horizon raw bias coefficient class. -/
def rawClass (T : ℝ≥0) : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas
    (coefficient_predictable hB hBmeas hBcont F x hF hx hf)
    (coefficient_memLp hB hBmeas hBcont F x hF hx hf hK hfbound T)

theorem rawClass_coe (T : ℝ≥0) :
    ⇑(rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)
      =ᵐ[(timeMeasure_T T).prod μ]
        fun z => deriv f (X z.1 z.2) * diffusion F (X z.1 z.2) :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas _ _

/-- Restriction of actual bias classes agrees with the smaller-horizon class. -/
theorem rawClass_restrict (a T : ℝ≥0) (haT : a ≤ T) :
    HorizonRestriction.restrict a T haT hBmeas
      (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) =
    rawClass hB hBmeas hBcont F x hF hx hf hK hfbound a := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  refine (HorizonRestriction.restrict_coeFn_product a T haT hBmeas _).trans ?_
  exact ((Measure.absolutelyContinuous_of_le
    (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right haT) le_rfl) le_rfl)).ae_eq
    (rawClass_coe hB hBmeas hBcont F x hF hx hf hK hfbound T)).trans
      (rawClass_coe hB hBmeas hBcont F x hF hx hf hK hfbound a).symm

/-- Continuous Itô representatives agree on every smaller prefix. -/
theorem noise_restrict (a T : ℝ≥0) (haT : a ≤ T) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      itoContinuousMod a hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound a) t ω =
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω := by
  simpa only [rawClass_restrict hB hBmeas hBcont F x hF hx hf hK hfbound a T haT]
    using HorizonRestriction.itoContinuousMod_restrict hB a T haT hBmeas hBcont
      (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)

/-- The local class is the actual stopped global bias coefficient. -/
def localClass (T : ℝ≥0) (n : ℕ) : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  augStopLp T hBmeas (StoppingApproximation.cap T (τ n))
    (StoppingApproximation.cap_isStoppingTime _ T (hτ n))
    (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)

/-- The stopped class has the literal compact stopped-state coefficient. -/
theorem localClass_coe (T : ℝ≥0) (n : ℕ) :
    ⇑(localClass hB hBmeas hBcont F x hF hx hf hK hfbound T n)
      =ᵐ[(timeMeasure_T T).prod μ] fun z =>
        deriv f (CIRLyapunovFormula.state (S n) z.1 z.2) *
          CIRLyapunovFormula.diffusionCoefficient (S n) z.1 z.2 := by
  filter_upwards [coeFn_augStopLp T hBmeas (StoppingApproximation.cap T (τ n))
      (StoppingApproximation.cap_isStoppingTime _ T (hτ n))
      (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T),
    rawClass_coe hB hBmeas hBcont F x hF hx hf hK hfbound T,
    Measure.quasiMeasurePreserving_snd.ae
      (CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hbound),
    Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ s ∂timeMeasure_T T, s ∈ Ioc (0 : ℝ≥0) T from
        ae_restrict_mem measurableSet_Ioc)] with z hstop hraw hagree hz
  unfold localClass
  rw [hstop, hraw, StoppedIntegrandLimit.mask_eq_if]
  unfold CIRLyapunovFormula.diffusionCoefficient CIRPredictable.stoppingMask
  change _ = deriv f (CIRLyapunovFormula.state (S n) z.1 z.2) *
    ((if (z.1 : WithTop ℝ≥0) ≤ τ n z.2 then 1 else 0) *
      diffusion F (CIRLyapunovFormula.state (S n) z.1 z.2))
  by_cases he : (z.1 : WithTop ℝ≥0) ≤ τ n z.2
  · have hc : z.1 ≤ StoppingApproximation.cap T (τ n) z.2 := by
      rw [← WithTop.coe_le_coe, StoppingApproximation.coe_cap]
      exact le_min he (WithTop.coe_le_coe.mpr hz.2)
    rw [ite_eq_left hc, one_mul, ite_eq_left he, one_mul]
    have hs : CIRLyapunovFormula.state (S n) z.1 z.2 = X z.1 z.2 := by
      exact (CIRStoppedCoefficients.stoppedState_eq_before he).trans (hagree n z.1 he).symm
    rw [hs]
  · have hc : ¬z.1 ≤ StoppingApproximation.cap T (τ n) z.2 := by
      intro hc
      have hh := WithTop.coe_le_coe.mpr hc
      rw [StoppingApproximation.coe_cap] at hh
      exact he (hh.trans (min_le_left _ _))
    simp only [ite_eq_right hc, ite_eq_right he, zero_mul, mul_zero]

/-- One event identifies every local noise prefix with the global bias noise
at the actual capped exit time. -/
theorem local_noise_eq (T : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      itoContinuousMod T hBmeas
        (localClass hB hBmeas hBcont F x hF hx hf hK hfbound T n) t ω =
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)
        (StoppingApproximation.cap t (τ n) ω) ω :=
  AugmentedStoppedProcess.continuousMod_augStopLp_cap hB T hBmeas hBcont
    (hτ n) (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)

variable (D : Finset ℝ) (hf2 : ContDiffOn ℝ 2 f (Ioi 0 \ (D : Set ℝ)))
  {C : ℝ} (hC : 0 ≤ C)
  (hgen : ∀ y, 0 < y → y ∉ D →
    |Switching.GeneratorIdentity.generator F f y| ≤ C * (1 + y))

include hf2 hC hgen

/-- The actual stopped CIR satisfies the finite-contact Itô formula. Every
occupation, SDE, and compact second-derivative premise is discharged here. -/
theorem local_formula (T : ℝ≥0) (n : ℕ) :
    ∀ᵐ ω ∂μ, f (CIRLyapunovFormula.state (S n) T ω) = f x +
      (∫ s, deriv f (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.driftCoefficient (S n) s ω +
        (1 / 2 : ℝ) * PiecewiseTaylor.secondDerivative f D
          (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.diffusionCoefficient (S n) s ω ^ 2 ∂timeMeasure_T T) +
      itoContinuousMod T hBmeas
        (localClass hB hBmeas hBcont F x hF hx hf hK hfbound T n) T ω := by
  have hFp : 0 < F := lt_trans zero_lt_one hF
  have ha := lower_pos x n
  have hi : x ∈ Icc (lower x n) (upper x n) :=
    ⟨(initial_mem_interval hx n).1.le, (initial_mem_interval hx n).2.le⟩
  let K₂ : ℝ≥0 := ⟨((C + K) * (1 + upper x n)) / (lower x n / F), by
    apply div_nonneg
    · exact mul_nonneg (add_nonneg hC hK) (by linarith [hi.2])
    · exact div_nonneg ha.le hFp.le⟩
  have hsecond : ∀ y ∈ Icc (lower x n) (upper x n), y ∉ D →
      |iteratedDeriv 2 f y| ≤ K₂ := by
    intro y hy hd
    have hyp := ha.trans_le hy.1
    change |iteratedDeriv 2 f y| ≤ ((C + K) * (1 + upper x n)) / (lower x n / F)
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      CIRBiasRegularity.second_deriv_abs_le hFp ha hy hC (hfbound y hyp) (hgen y hyp hd)
  have havoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      CIRLyapunovFormula.diffusionCoefficient (S n) z.1 z.2 ^ 2 ≠ 0 →
        CIRLyapunovFormula.state (S n) z.1 z.2 ∉ D := by
    have hall := (eventually_all_finset D).mpr (fun c _ =>
      CIRSingletonOccupation.stopped_ae_avoid_singleton (S n) hB hBcont hFp ha hi T c)
    filter_upwards [hall] with z hz hσ hc
    have hm : 0 < CIRSingletonOccupation.mask (S n) z.1 z.2 := by
      unfold CIRLyapunovFormula.diffusionCoefficient CIRPredictable.stoppingMask at hσ
      split_ifs at hσ with he
      · change 0 < if _ then (1 : ℝ) else 0
        rw [ite_eq_left he]
        exact zero_lt_one
      · simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), ne_eq, not_true_eq_false] at hσ
    exact hz _ hc hm rfl
  obtain ⟨ψ, hψ, he⟩ := PiecewiseItoFormula.terminal_formula hB T hBmeas hBcont
    isOpen_Ioi hf D hf2 (CIRLyapunovFormula.interval_subset_positive ha) hsecond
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
    (CIRLyapunovFormula.state_equation (S n) hB hBcont hFp hi T) havoid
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
      (∫ s, generator F f D (X s ω) ∂timeMeasure_T T) +
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) T ω := by
  have hl := ae_all_iff.mpr (fun n : ℕ =>
    local_formula hB hBmeas hBcont F x hF hx hf hK hfbound D hf2 hC hgen T n)
  have hn := ae_all_iff.mpr (fun n : ℕ =>
    local_noise_eq hB hBmeas hBcont F x hF hx hf hK hfbound T n)
  filter_upwards [hl, hn,
    CIRUnclippedPath.local_agreement_ae hB hBmeas hBcont F x hF hx hbound,
    CIRConstructedProcess.exits_unbounded_ae hB hBmeas hBcont F x hF hx,
    CIRSingletonOccupation.ae_path_finite_occupation_null_all_horizons
      hB hBmeas hBcont F x hF hx D] with ω hlocal hnoise hagree hexit havoid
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
  have havoidT : ∀ᵐ s ∂timeMeasure_T T, X s ω ∉ D := by
    simpa only [ae_iff, not_not] using havoid T
  have hd : (∫ s, deriv f (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.driftCoefficient (S n) s ω +
        (1 / 2 : ℝ) * PiecewiseTaylor.secondDerivative f D
          (CIRLyapunovFormula.state (S n) s ω) *
          CIRLyapunovFormula.diffusionCoefficient (S n) s ω ^ 2 ∂timeMeasure_T T) =
      ∫ s, generator F f D (X s ω) ∂timeMeasure_T T := by
    apply integral_congr_ae
    filter_upwards [havoidT, show ∀ᵐ s ∂timeMeasure_T T,
      s ∈ Ioc (0 : ℝ≥0) T from ae_restrict_mem measurableSet_Ioc] with s hs ht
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
    rw [hstate s ht.2, hβ, hσ, hsq, generator_eq hs]
    simp only [PiecewiseTaylor.secondDerivative, ite_eq_right hs,
      Switching.GeneratorIdentity.generator, iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  have he := hlocal n
  rw [hstate T le_rfl, hd, hnoise n T le_rfl, hcap] at he
  exact he

omit hK hfbound in
/-- Actual first moments make the generator representative product-integrable. -/
theorem generator_integrable_prod (T : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω => generator F f D (X z.1 z.2))
      ((timeMeasure_T T).prod μ) := by
  apply (((integrable_const (1 : ℝ)).add ((A).integrable_prod T)).const_mul C).mono'
    (generator_comp_measurable hf D hf2 (A).measurable
      (fun z => (A).positive z.1 z.2)).aestronglyMeasurable
  exact ae_of_all _ (fun z => by
    simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.mul_apply, Function.uncurry_def] using
      generator_abs_le hC hgen ((A).positive z.1 z.2))

omit hK hfbound in
/-- The genuine generator primitive is continuous on every path. Its possible
jumps at contacts cause no difficulty because it is locally integrable. -/
theorem generatorPrimitive_continuous (ω : Ω) :
    Continuous (fun t : ℝ≥0 => ∫ s, generator F f D (X s ω) ∂timeMeasure_T t) := by
  have hXr : Continuous (fun s : ℝ => X s.toNNReal ω) :=
    ((A).continuous ω).comp (by fun_prop)
  have hgm : Measurable (fun s : ℝ => generator F f D (X s.toNNReal ω)) :=
    generator_comp_measurable hf D hf2 hXr.measurable (fun s => (A).positive _ ω)
  have hint (a b : ℝ) : IntervalIntegrable
      (fun s : ℝ => generator F f D (X s.toNNReal ω)) volume a b := by
    apply ((continuous_const.mul (continuous_const.add hXr)).intervalIntegrable a b).mono_fun'
      hgm.aestronglyMeasurable
    exact ae_of_all _ (fun s => by
      change |generator F f D (X s.toNNReal ω)| ≤ C * (1 + X s.toNNReal ω)
      exact generator_abs_le hC hgen
        (CIRUnclippedPath.process_positive hB hBmeas hBcont F x hF hx _ ω))
  have hc := (intervalIntegral.continuous_primitive hint 0).comp NNReal.continuous_coe
  convert hc using 1
  funext t
  change (∫ s, generator F f D (X s ω) ∂timeMeasure_T t) =
    ∫ s in 0..(t : ℝ), generator F f D (X s.toNNReal ω)
  simpa only [Real.toNNReal_coe] using
    (CIRTimeBridge.intervalIntegral_eq t
      (fun s => generator F f D (X s.toNNReal ω))).symm

/-- A fixed-time formula uses the same actual raw class on a larger horizon. -/
theorem formula_at (T t : ℝ≥0) (ht : t ≤ T) :
    ∀ᵐ ω ∂μ, f (X t ω) = f x +
      (∫ s, generator F f D (X s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω := by
  filter_upwards [terminal_formula hB hBmeas hBcont F x hF hx hf hK hfbound
      D hf2 hC hgen t,
    noise_restrict hB hBmeas hBcont F x hF hx hf hK hfbound t T ht] with ω he hn
  rwa [hn t le_rfl] at he

/-- The actual finite-contact bias formula holds simultaneously for every
horizon time, permitting evaluation at random switching times. -/
theorem formula (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → f (X t ω) = f x +
      (∫ s, generator F f D (X s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω := by
  have hfc (ω : Ω) : Continuous (fun t : ℝ≥0 => f (X t ω)) :=
    (continuousOn_iff_continuous_domRestrict.1 hf.continuousOn).comp
      (((A).continuous ω).subtype_mk (fun t => (A).positive t ω))
  have hl : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => f (X t ω)) :=
    ae_of_all _ (fun ω => (hfc ω).comp continuous_subtype_val)
  have hr : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      f x + (∫ s, generator F f D (X s ω) ∂timeMeasure_T t) +
        itoContinuousMod T hBmeas
          (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont
      (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)] with ω hm
    exact (continuous_const.add
      ((generatorPrimitive_continuous hB hBmeas hBcont F x hF hx hf D hf2 hC hgen ω).comp
        continuous_subtype_val)).add
      (hm.comp_continuous continuous_subtype_val (fun t => t.property))
  have he := indistinguishable_of_modification hl hr
    (fun t : Icc (0 : ℝ≥0) T =>
      formula_at hB hBmeas hBcont F x hF hx hf hK hfbound D hf2 hC hgen T t t.property.2)
  filter_upwards [he] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩

omit hf hK hfbound hf2 hC hgen in
/-- The representative equals the paper's literal generator product-a.e. -/
theorem generator_ae_eq (T : ℝ≥0) :
    (fun z : ℝ≥0 × Ω => generator F f D (X z.1 z.2))
      =ᵐ[(timeMeasure_T T).prod μ]
        fun z => Switching.GeneratorIdentity.generator F f (X z.1 z.2) := by
  filter_upwards [CIRSingletonOccupation.ae_avoid_countable
    hB hBmeas hBcont F x hF hx T D.finite_toSet.countable] with z hz
  exact generator_eq hz

omit hf hK hfbound hf2 hC hgen in
/-- One event identifies the representative and literal generator time integrals
for every finite horizon, including random choices of the horizon. -/
theorem generator_integral_eq_all_horizons :
    ∀ᵐ ω ∂μ, ∀ T : ℝ≥0,
      (∫ s, generator F f D (X s ω) ∂timeMeasure_T T) =
        ∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T T := by
  filter_upwards [CIRSingletonOccupation.ae_path_finite_occupation_null_all_horizons
    hB hBmeas hBcont F x hF hx D] with ω hω T
  apply integral_congr_ae
  have hav : ∀ᵐ s ∂timeMeasure_T T, X s ω ∉ D := by
    simpa only [ae_iff, not_not] using hω T
  exact hav.mono (fun _ hs => generator_eq hs)

omit hK hfbound in
/-- The paper's literal generator itself is genuinely product-integrable. -/
theorem actual_generator_integrable_prod (T : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω =>
      Switching.GeneratorIdentity.generator F f (X z.1 z.2)) ((timeMeasure_T T).prod μ) :=
  (generator_integrable_prod hB hBmeas hBcont F x hF hx hf D hf2 hC hgen T).congr
    (generator_ae_eq hB hBmeas hBcont F x hF hx (f := f) D T)

/-- The common-event formula can use exactly the paper's literal CIR generator. -/
theorem formula_actual_generator (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → f (X t ω) = f x +
      (∫ s, Switching.GeneratorIdentity.generator F f (X s ω) ∂timeMeasure_T t) +
      itoContinuousMod T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) t ω := by
  filter_upwards [formula hB hBmeas hBcont F x hF hx hf hK hfbound D hf2 hC hgen T,
    generator_integral_eq_all_horizons hB hBmeas hBcont F x hF hx (f := f) D]
    with ω he hg t ht
  rw [← hg t]
  exact he t ht

/-- At the horizon, the noise is the actual terminal Itô CLM output. -/
theorem terminal_formula_clm (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, f (X T ω) = f x +
      (∫ s, generator F f D (X s ω) ∂timeMeasure_T T) +
      itoIntegralCLM_T hB T hBmeas
        (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) ω := by
  have hm := itoContinuousMod_modification hB T hBmeas hBcont
    (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) (t := T) le_rfl
  rw [MathFin.ItoIntegralProcessGeneral.itoProcessCLM_terminal_eq hB T hBmeas] at hm
  filter_upwards [terminal_formula hB hBmeas hBcont F x hF hx hf hK hfbound
    D hf2 hC hgen T, hm] with ω he hm
  rwa [hm] at he

omit hf2 hC hgen in
/-- The actual terminal noise is integrable and centered. -/
theorem terminal_integrable_and_centered (T : ℝ≥0) :
    Integrable (itoIntegralCLM_T hB T hBmeas
      (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) : Ω → ℝ) μ ∧
    (∫ ω, itoIntegralCLM_T hB T hBmeas
      (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T) ω ∂μ) = 0 :=
  ⟨(Lp.memLp _).integrable (by norm_num),
    MathFin.ItoIntegralProcessGeneral.integral_itoIntegralCLM_T hB T hBmeas _⟩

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
        (∫ s, generator F f D (X s ω) ∂timeMeasure_T t) + M t ω) := by
  obtain ⟨M, hMc, hMm, hMmod, hMfreeze, hMeq⟩ :=
    FilteredItoMartingale.exists_continuous_martingale_modification hBF T hBmeas hBcont
      hnull (rawClass hB hBmeas hBcont F x hF hx hf hK hfbound T)
  refine ⟨M, hMc, hMm, hMmod, hMfreeze, ?_⟩
  filter_upwards [formula hB hBmeas hBcont F x hF hx hf hK hfbound D hf2 hC hgen T,
    hMeq] with ω he hm t ht
  rw [hm t ht]
  exact he t ht

end ItoPort.CIRBiasIto
