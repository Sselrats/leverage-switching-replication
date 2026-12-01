import ItoPort.CIRFilteredStoppedDynkin

/-!
Unbounded finite-mean stopping for the actual finite-contact CIR Ito formula.
The driving filtration is arbitrary and supplied. No stopped formula or
centering conclusion is an input.
-/

noncomputable section
namespace ItoPort.CIRFiniteContactStoppedDynkin
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    {K : ℝ} (hK : 0 ≤ K) (hfbound : ∀ y, 0 < y → |deriv f y| ≤ K)
    (D : Finset ℝ) (hf2 : ContDiffOn ℝ 2 f (Ioi 0 \ (D : Set ℝ)))
    {C : ℝ} (hC : 0 ≤ C)
    (hgen : ∀ y, 0 < y → y ∉ D →
      |Switching.GeneratorIdentity.generator F f y| ≤ C * (1+y))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ)
    (hmean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤)

local notation "S" => CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx
local notation "Y" => CIRStoppingOccupation.terminalState S τ
local notation "N" => CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hfbound τ
local notation "G" => CIRFilteredStoppedDynkin.generatorIntegral hB hBm hBc F x hF hx (f := f) τ

include hf2 hC hgen in
theorem stopped_formula : ∀ᵐ ω ∂μ, f (Y ω) = f x + G ω + N ω := by
  have he := ae_all_iff.mpr fun n : ℕ => CIRBiasIto.formula_actual_generator
    hB.toIsPreBrownianReal hBm hBc F x hF hx hf hK hfbound D hf2 hC hgen n
  filter_upwards [he] with ω hω
  let r := (τ ω).untopD 0
  have h := hω (AllTimePathGluing.horizonIndex r) r (AllTimePathGluing.lt_horizonIndex r).le
  simpa only [CIRFilteredStoppedDynkin.generatorIntegral, CIRStoppingOccupation.terminalState,
    CIRStoppedBiasNoise.terminalNoise, AllTimePathGluing.rawProcess,
    CIRConstructedProcess.construct, r] using h

include hnull hτ hmean hf hf2 hK hfbound hC hgen in
theorem expected_identity :
    Integrable (fun ω => f (Y ω)) μ ∧ Integrable G μ ∧
      (∫ ω, f (Y ω) ∂μ) = f x + ∫ ω, G ω ∂μ := by
  have hfi := CIRFilteredStoppedDynkin.terminal_bias_integrable
    hB hBm hBc hnull F x hF hx hf hK hfbound τ hτ hmean
  have hn := CIRFilteredStoppedBiasNoise.terminalNoise_memLp_centered
    hB hBm hBc F x hF hx hf hK hfbound hnull τ hτ hmean
  have hNi : Integrable N μ := hn.1.integrable (by norm_num)
  have he := stopped_formula hB hBm hBc F x hF hx hf hK hfbound D hf2 hC hgen τ
  have hgi : Integrable G μ := by
    apply ((hfi.sub (integrable_const (f x))).sub hNi).congr
    filter_upwards [he] with ω hω
    change f (Y ω) - f x - N ω = G ω
    linarith
  have hbase : Integrable (fun ω => f x + G ω) μ := (integrable_const (f x)).add hgi
  refine ⟨hfi, hgi, ?_⟩
  rw [integral_congr_ae he,
    integral_add hbase hNi,
    integral_add (integrable_const (f x)) hgi, hn.2.2.2]
  simp

end ItoPort.CIRFiniteContactStoppedDynkin
