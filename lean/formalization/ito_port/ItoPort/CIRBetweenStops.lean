import ItoPort.CIRFilteredStoppedDynkin

/-!
Expected Dynkin and occupation identities between two integrable stopping
times of the same actual CIR process. The state at the earlier stop is random;
its integrability is proved. These are unconditional expected identities, not
conditional optional-sampling assertions for arbitrary random label selection.
-/

noncomputable section
namespace ItoPort.CIRBetweenStops
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open scoped NNReal ENNReal Topology

theorem integral_between_eq_sub {f : ℝ≥0 → ℝ} {s t : ℝ≥0}
    (hst : s ≤ t) (hf : Integrable f (timeMeasure_T t)) :
    (∫ r in Ioc s t, f r ∂timeMeasure) =
      (∫ r, f r ∂timeMeasure_T t) - ∫ r, f r ∂timeMeasure_T s := by
  have he : Ioc (0 : ℝ≥0) t \ Ioc 0 s = Ioc s t := by
    ext r
    simp only [Set.mem_sdiff, mem_Ioc]
    constructor
    · rintro ⟨⟨hr, hrt⟩, h⟩
      exact ⟨lt_of_not_ge (fun hrs => h ⟨hr, hrs⟩), hrt⟩
    · rintro ⟨hsr, hrt⟩
      exact ⟨⟨(bot_le : (0 : ℝ≥0) ≤ s).trans_lt hsr, hrt⟩, fun h => hsr.not_ge h.2⟩
  rw [← he]
  exact setIntegral_sdiff measurableSet_Ioc hf (Ioc_subset_Ioc_right hst)

def finiteTime {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 := (τ ω).untopD 0

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
  (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
  (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
  (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
  {τ σ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ)
  (hτσ : ∀ᵐ ω ∂μ, τ ω ≤ σ ω) (hmean : (∫⁻ ω, σ ω ∂μ) ≠ ⊤)

local notation "S" => CIRConstructedProcess.construct hB.toIsPreBrownianReal hBm hBc F x hF hx
local notation "Y" => CIRStoppingOccupation.terminalState S

omit [IsProbabilityMeasure μ] in
include hτσ hmean in
theorem earlier_finite_mean : (∫⁻ ω, τ ω ∂μ) ≠ ⊤ :=
  ne_top_of_le_ne_top hmean (lintegral_mono_ae hτσ)

omit [IsProbabilityMeasure μ] in
include hτ hσ hτσ hmean in
theorem finite_time_order : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ ∧ σ ω ≠ ⊤ ∧ finiteTime τ ω ≤ finiteTime σ ω := by
  have ht := ae_lt_top (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
    (earlier_finite_mean hτσ hmean)
  have hs := ae_lt_top (hσ.measurable.mono hσ.measurableSpace_le le_rfl) hmean
  filter_upwards [ht, hs, hτσ] with ω ht hs ho
  refine ⟨ht.ne, hs.ne, ?_⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ht.ne
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hs.ne
  simpa only [finiteTime, ← ha, ← hb, WithTop.untopD_coe] using WithTop.coe_le_coe.mp
    (show (a : WithTop ℝ≥0) ≤ (b : WithTop ℝ≥0) by simpa only [ha, hb] using ho)

def integralBetween (f : ℝ → ℝ) (τ σ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ :=
  ∫ t in Ioc (finiteTime τ ω) (finiteTime σ ω), f ((S).process t ω) ∂timeMeasure

include hτ hσ hτσ hmean hnull in
theorem dynkin {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv f))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ y, 0 < y → |deriv f y| ≤ K) :
    Integrable (fun ω => f (Y τ ω)) μ ∧ Integrable (fun ω => f (Y σ ω)) μ ∧
      Integrable (integralBetween hB hBm hBc F x hF hx
        (Switching.GeneratorIdentity.generator F f) τ σ) μ ∧
      (∫ ω, f (Y σ ω) ∂μ) - (∫ ω, f (Y τ ω) ∂μ) =
        ∫ ω, integralBetween hB hBm hBc F x hF hx
          (Switching.GeneratorIdentity.generator F f) τ σ ω ∂μ := by
  have ht := CIRFilteredStoppedDynkin.expected_identity hB hBm hBc hnull F x hF hx
    hf hlip hK hb τ hτ (earlier_finite_mean hτσ hmean)
  have hs := CIRFilteredStoppedDynkin.expected_identity hB hBm hBc hnull F x hF hx
    hf hlip hK hb σ hσ hmean
  let G := CIRFilteredStoppedDynkin.generatorIntegral hB hBm hBc F x hF hx (f := f)
  have he : integralBetween hB hBm hBc F x hF hx
      (Switching.GeneratorIdentity.generator F f) τ σ =ᵐ[μ] fun ω => G σ ω - G τ ω := by
    filter_upwards [finite_time_order hτ hσ hτσ hmean] with ω ho
    exact integral_between_eq_sub ho.2.2
      (C11CIRBiasIto.generator_path_integrable hB.toIsPreBrownianReal hBm hBc F x hF hx
        hf hlip (finiteTime σ ω) ω)
  refine ⟨ht.1, hs.1, (hs.2.1.sub ht.2.1).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hs.2.1 ht.2.1]
  change _ = (∫ ω, G σ ω ∂μ) - ∫ ω, G τ ω ∂μ
  linarith [ht.2.2, hs.2.2]

include hτ hσ hτσ hmean hnull in
theorem noise_difference {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ y, 0 < y → |deriv f y| ≤ K) :
    MemLp (fun ω => CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hb σ ω -
      CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hb τ ω) 2 μ ∧
    (∫ ω, CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hb σ ω -
      CIRStoppedBiasNoise.terminalNoise hB hBm hBc F x hF hx hf hK hb τ ω ∂μ) = 0 := by
  have ht := CIRFilteredStoppedBiasNoise.terminalNoise_memLp_centered hB hBm hBc F x hF hx
    hf hK hb hnull τ hτ (earlier_finite_mean hτσ hmean)
  have hs := CIRFilteredStoppedBiasNoise.terminalNoise_memLp_centered hB hBm hBc F x hF hx
    hf hK hb hnull σ hσ hmean
  refine ⟨hs.1.sub ht.1, ?_⟩
  rw [integral_sub (hs.1.integrable (by norm_num)) (ht.1.integrable (by norm_num)),
    hs.2.2.2, ht.2.2.2, sub_self]

end ItoPort.CIRBetweenStops
