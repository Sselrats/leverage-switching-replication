import ItoPort.CIRStoppingEnergy
import ItoPort.StoppedL2Limit
import ItoPort.CIRBiasIto
import ItoPort.AugmentedStopAlgebra

/-!
# A bounded-slope CIR Ito integral at an integrable stopping time

The terminal value is obtained from the existing finite-horizon raw integrals
on one countable-horizon compatibility event. The actual stopped isometry,
the proved CIR occupation estimate, and a second-moment limit argument prove
L² membership and zero mean. The stopping-time hypothesis here is explicitly
for the augmented natural filtration; the occupation/energy modules themselves
allow any supplied Brownian filtration.
-/

noncomputable section
namespace ItoPort.CIRStoppedBiasNoise
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    {K : ℝ} (hK : 0 ≤ K) (hfbound : ∀ y, 0 < y → |deriv f y| ≤ K)

local notation "S" => CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx
local notation "φ" => CIRBiasIto.rawClass hB.toIsPreBrownianReal hBm hBc F x hF hx hf hK hfbound

def terminalNoise (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  AllTimePathGluing.rawProcess (fun n => itoContinuousMod n hBm (φ n)) ((τ ω).untopD 0) ω

theorem coherent_ae : ∀ᵐ ω ∂μ,
    AllTimePathGluing.Coherent (fun n => itoContinuousMod n hBm (φ n)) ω := by
  apply ae_all_iff.mpr
  intro m
  apply ae_all_iff.mpr
  intro n
  rcases le_total m n with hmn | hnm
  · filter_upwards [CIRBiasIto.noise_restrict hB.toIsPreBrownianReal hBm hBc F x hF hx
      hf hK hfbound m n (Nat.cast_le.mpr hmn)] with ω hω t htm _
    exact hω t htm
  · filter_upwards [CIRBiasIto.noise_restrict hB.toIsPreBrownianReal hBm hBc F x hF hx
      hf hK hfbound n m (Nat.cast_le.mpr hnm)] with ω hω t _ htn
    exact (hω t htn).symm

theorem terminalNoise_eq_at_cap (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, τ ω ≤ n →
      itoContinuousMod n hBm (φ n) (StoppingApproximation.cap n τ ω) ω =
        terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ ω := by
  filter_upwards [coherent_ae hB hBm hBc F x hF hx hf hK hfbound] with ω hω n hn
  have hfinite : τ ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) hn
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hrn : r ≤ (n : ℝ≥0) := WithTop.coe_le_coe.mp (by rw [hr]; exact hn)
  have hcap : StoppingApproximation.cap n τ ω = r := by
    rw [StoppingApproximation.cap_of_coe n τ hr.symm, min_eq_left hrn]
  rw [hcap]
  change _ = AllTimePathGluing.rawProcess _ ((τ ω).untopD 0) ω
  rw [← hr, WithTop.untopD_coe]
  exact (AllTimePathGluing.rawProcess_eq _ hω n hrn).symm

variable (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBm) τ)
    (hmean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤)
include hB hBm hnull hτ

omit [IsProbabilityMeasure μ] in
theorem stoppingTime_supplied : IsStoppingTime 𝓕 τ := fun t =>
  (FilteredBrownianBridge.augmented_le hB hBm hnull t) _ (hτ t)

include hmean hf hK hfbound

theorem coefficient_global_energy :
    MemLp (fun z : ℝ≥0 × Ω => CIRPredictable.stoppingMask τ z.1 z.2 *
      deriv f ((S).process z.1 z.2) * Real.sqrt (2 * (S).process z.1 z.2 / F)) 2
        (timeMeasure.prod μ) ∧
    (∫ z : ℝ≥0 × Ω, (CIRPredictable.stoppingMask τ z.1 z.2 *
      deriv f ((S).process z.1 z.2) * Real.sqrt (2 * (S).process z.1 z.2 / F)) ^ 2
        ∂timeMeasure.prod μ) ≤
      (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) := by
  have hXp := CIRPredictable.state_stronglyPredictable
    (CIRConstructedProcess.adapted_to_filtered hB hBm hBc hnull F x hF hx) (S).continuous
  have hc := hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hHp : IsStronglyPredictable 𝓕 (fun t ω => deriv f ((S).process t ω)) :=
    ((continuousOn_iff_continuous_domRestrict.1 hc).measurable.comp
      (hXp.measurable.subtype_mk (p := fun y : ℝ => y ∈ Ioi 0)
        (h := fun z => (S).positive z.1 z.2))).stronglyMeasurable
  exact CIRStoppingEnergy.stopped_coefficient_memLp_and_energy S τ hB hBc hnull
    (stoppingTime_supplied hB hBm hnull τ hτ) hmean (zero_lt_one.trans hF) hK hHp
    (fun t ω => hfbound _ ((S).positive t ω))

theorem capped_second_moment_le (T : ℝ≥0) :
    (∫ ω, (itoContinuousMod T hBm (φ T) (StoppingApproximation.cap T τ ω) ω) ^ 2 ∂μ) ≤
      (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) := by
  let c := StoppingApproximation.cap T τ
  have hc := StoppingApproximation.cap_isStoppingTime (augFiltration (μ := μ) hBm) T hτ
  let J := itoIntegralCLM_T hB.toIsPreBrownianReal T hBm (augStopLp T hBm c hc (φ T))
  have he := AugmentedStoppedIto.integral_augStopLp_cap hB.toIsPreBrownianReal T hBm hBc hτ (φ T)
  have hnorm : (∫ ω, (itoContinuousMod T hBm (φ T) (c ω) ω) ^ 2 ∂μ) =
      ∫ z, (StoppedIntegrandLimit.mask c z * (φ T) z) ^ 2 ∂(timeMeasure_T T).prod μ := by
    calc
      _ = ∫ ω, (J ω) ^ 2 ∂μ := integral_congr_ae (he.mono fun ω hω => congrArg (fun y => y ^ 2) hω.symm)
      _ = ‖J‖ ^ 2 := (lp_two_norm_sq J).symm
      _ = ‖augStopLp T hBm c hc (φ T)‖ ^ 2 := by rw [itoIntegralCLM_T_norm]
      _ = _ := AugmentedStopAlgebra.norm_augStopLp_sq T hBm c hc (φ T)
  rw [hnorm]
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hec : (fun z => (StoppedIntegrandLimit.mask c z * (φ T) z) ^ 2) =ᵐ[(timeMeasure_T T).prod μ]
      fun z : ℝ≥0 × Ω => (CIRPredictable.stoppingMask τ z.1 z.2 *
        deriv f ((S).process z.1 z.2) * Real.sqrt (2 * (S).process z.1 z.2 / F)) ^ 2 := by
    filter_upwards [ht, CIRBiasIto.rawClass_coe hB.toIsPreBrownianReal hBm hBc F x hF hx
      hf hK hfbound T] with z htz hφz
    have hm := StoppedDrift.stoppingMask_eq_capMask T τ z.2 htz.2
    have hmask : StoppedIntegrandLimit.mask c z = CIRPredictable.stoppingMask τ z.1 z.2 := by
      simpa only [StoppedIntegrandLimit.mask, CIRPredictable.stoppingMask, WithTop.coe_le_coe] using hm.symm
    rw [hmask, hφz]
    simp only [CIRLocalCoefficients.diffusion, mul_assoc, CIRConstructedProcess.construct]
  rw [integral_congr_ae hec]
  obtain ⟨hLp, hb⟩ := coefficient_global_energy hB hBm hBc hnull F x hF hx hf hK hfbound τ hτ hmean
  exact (integral_mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    (ae_of_all _ fun z => sq_nonneg _) hLp.integrable_sq).trans hb

/-- The common-path terminal value of the actual stopped finite-horizon
integrals lies in L² and has expectation zero. Their L¹ convergence is also proved. -/
theorem terminalNoise_memLp_centered :
    MemLp (terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ) 2 μ ∧
      (∫ ω, terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ ω ^ 2 ∂μ) ≤
        (2 * K ^ 2 / F) * (x + ∫ ω, StoppingTimeFiniteMean.realTime τ ω ∂μ) ∧
      Tendsto (fun n : ℕ => ∫ ω, |itoContinuousMod n hBm (φ n)
        (StoppingApproximation.cap n τ ω) ω -
          terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ ω| ∂μ) atTop (𝓝 0) ∧
      (∫ ω, terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ ω ∂μ) = 0 := by
  have htm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  apply StoppedL2Limit.memLp_and_centered htm ((ae_lt_top htm hmean).mono fun _ h => h.ne)
  · intro n
    exact AugmentedStoppedIto.stopped_memLp hB.toIsPreBrownianReal n hBm hBc
      (StoppingApproximation.cap_isStoppingTime _ n hτ) (StoppingApproximation.cap_le n τ) (φ n)
  · exact fun n => capped_second_moment_le hB hBm hBc hnull F x hF hx hf hK hfbound τ hτ hmean n
  · intro n
    exact (AugmentedStoppedIto.stopped_integrable_centered hB.toIsPreBrownianReal n hBm hBc
      (StoppingApproximation.cap_isStoppingTime _ n hτ) (StoppingApproximation.cap_le n τ) (φ n)).2
  · exact terminalNoise_eq_at_cap hB hBm hBc F x hF hx hf hK hfbound τ

end ItoPort.CIRStoppedBiasNoise
