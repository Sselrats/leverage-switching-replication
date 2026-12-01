import ItoPort.CIRStoppedBiasNoise
import ItoPort.C11CIRBiasIto

/-!
# Bounded-slope Dynkin identity at an integrable stopping time

The bias is C¹ with locally Lipschitz derivative on positive states. Its signed
generator time integral is integrable because the actual common-event Ito
formula identifies it with an integrable terminal bias minus the genuine
centered L² noise. Absolute integrability of the generator over random time is
not asserted. This theorem currently uses augmented-natural stopping times;
random initial states and conditional restarts are not included.
-/

noncomputable section
namespace ItoPort.CIRStoppedDynkin
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv f))
    {K : ℝ} (hK : 0 ≤ K) (hfbound : ∀ y, 0 < y → |deriv f y| ≤ K)
    (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime (augFiltration (μ := μ) hBm) τ)
    (hmean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤)

local notation "S" => CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx
local notation "Y" => CIRStoppingOccupation.terminalState S τ
local notation "N" => CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ

def generatorIntegral (ω : Ω) : ℝ :=
  ∫ s, Switching.GeneratorIdentity.generator F f ((S).process s ω)
    ∂timeMeasure_T ((τ ω).untopD 0)

include hlip in
theorem stopped_formula : ∀ᵐ ω ∂μ,
    f (Y ω) = f x + generatorIntegral hB hBm hBc F x hF hx (f := f) τ ω + N ω := by
  have he := ae_all_iff.mpr fun n : ℕ => C11CIRBiasIto.formula hB.toIsPreBrownianReal
    hBm hBc F x hF hx hf hlip hK hfbound n
  filter_upwards [he] with ω hω
  let r := (τ ω).untopD 0
  have h := hω (AllTimePathGluing.horizonIndex r) r (AllTimePathGluing.lt_horizonIndex r).le
  simpa only [generatorIntegral, CIRStoppingOccupation.terminalState,
    CIRStoppedBiasNoise.terminalNoise, AllTimePathGluing.rawProcess,
    CIRConstructedProcess.construct, r] using h

include hnull hτ hmean hf hK hfbound in
theorem terminal_bias_integrable : Integrable (fun ω => f (Y ω)) μ := by
  obtain ⟨_, _, _, _, hYi, _⟩ := CIRStoppingOccupation.integrable_stopping_time_bounds
    S τ hB hBc hnull (CIRStoppedBiasNoise.stoppingTime_supplied hB hBm hnull τ hτ) hmean
  obtain ⟨C, _, hb⟩ := CIRConstructedMean.finite_family_linear_growth (fun _ : Unit => f)
    (fun _ y hy => ((hf y hy).contDiffAt (isOpen_Ioi.mem_nhds hy)).differentiableAt (by norm_num))
    (fun _ => ⟨K, hK, hfbound⟩)
  have htm := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hYm : Measurable Y := (S).measurable.comp ((htm.untopD 0).prodMk measurable_id)
  have hm := (continuousOn_iff_continuous_domRestrict.1 hf.continuousOn).measurable.comp
    (hYm.subtype_mk (p := fun y : ℝ => y ∈ Ioi 0) (h := fun ω => (S).positive _ ω))
  apply Switching.ExpectedBiasBoundary.integrable_of_linear_growth hYi hm.aestronglyMeasurable
  exact ae_of_all _ fun ω => hb () _ ((S).positive _ ω)

include hnull hτ hmean hf hlip hK hfbound in
/-- The actual unbounded-time Dynkin expectation has no stochastic-formula,
centering, or terminal-integrability premise. The stopping-time and finite-mean
hypotheses are explicit. -/
theorem expected_identity :
    Integrable (fun ω => f (Y ω)) μ ∧
      Integrable (generatorIntegral hB hBm hBc F x hF hx (f := f) τ) μ ∧
      (∫ ω, f (Y ω) ∂μ) = f x +
        ∫ ω, generatorIntegral hB hBm hBc F x hF hx (f := f) τ ω ∂μ := by
  have hfi := terminal_bias_integrable hB hBm hBc hnull F x hF hx hf hK hfbound τ hτ hmean
  have hnoise := CIRStoppedBiasNoise.terminalNoise_memLp_centered hB hBm hBc hnull
    F x hF hx hf hK hfbound τ hτ hmean
  have hNi : Integrable N μ := hnoise.1.integrable (by norm_num)
  have he := stopped_formula hB hBm hBc F x hF hx hf hlip hK hfbound τ
  have hgi : Integrable (generatorIntegral hB hBm hBc F x hF hx (f := f) τ) μ := by
    apply ((hfi.sub (integrable_const (f x))).sub hNi).congr
    filter_upwards [he] with ω hω
    dsimp only [Pi.sub_apply]
    linarith
  have hbase : Integrable (fun ω => f x +
      generatorIntegral hB hBm hBc F x hF hx (f := f) τ ω) μ := (integrable_const (f x)).add hgi
  refine ⟨hfi, hgi, ?_⟩
  rw [integral_congr_ae he, integral_add hbase hNi,
    integral_add (integrable_const (f x)) hgi, hnoise.2.2.2]
  simp

end ItoPort.CIRStoppedDynkin
