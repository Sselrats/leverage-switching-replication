import ItoPort.CIRStoppedBiasNoise

/-!
# An all-time continuous version of the actual CIR bias noise

Finite-horizon continuous adapted modifications are normalized to start at zero
on every path. Countable-horizon compatibility and the existing measurable-null
repair then construct one all-time continuous augmented-adapted noise. Every
finite prefix agrees on one event with the original raw Itô class. No stopping
or square identity is assumed.
-/

noncomputable section
namespace ItoPort.CIRContinuousBiasNoise
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessGeneral
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (F x : ℝ) (hF : 1 < F) (hx : 0 < x)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    {K : ℝ} (hK : 0 ≤ K) (hfbound : ∀ y, 0 < y → |deriv f y| ≤ K)

local notation "φ" => CIRBiasIto.rawClass hB.toIsPreBrownianReal hBm hBc F x hF hx hf hK hfbound

/-- The finite-horizon version retains an actual common-event identification. -/
structure FiniteNoise (T : ℝ≥0) where
  process : ℝ≥0 → Ω → ℝ
  continuous : ∀ ω, Continuous (fun t => process t ω)
  adapted : StronglyAdapted (augFiltration (μ := μ) hBm) process
  initial : ∀ ω, process 0 ω = 0
  agrees : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → process t ω = itoContinuousMod T hBm (φ T) t ω

theorem exists_finiteNoise (T : ℝ≥0) :
    Nonempty (FiniteNoise hB hBm hBc F x hF hx hf hK hfbound T) := by
  obtain ⟨Y, hYmod, hYcont, _, hYadapt⟩ :=
    exists_continuous_localMartingale_modification hB.toIsPreBrownianReal T hBm hBc (φ T)
  have hzero : Y 0 =ᵐ[μ] (fun _ => 0) := by
    have hz := hYmod 0 bot_le
    rw [itoProcessCLM_zero_time] at hz
    exact hz.trans (Lp.coeFn_zero ℝ 2 μ)
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω - Y 0 ω
  have hZc (ω : Ω) : Continuous (fun t => Z t ω) := (hYcont ω).sub continuous_const
  have hZa : StronglyAdapted (augFiltration (μ := μ) hBm) Z := fun t =>
    (hYadapt t).sub ((hYadapt 0).mono ((augFiltration (μ := μ) hBm).mono bot_le))
  have hmod (t : ℝ≥0) (ht : t ≤ T) :
      Z t =ᵐ[μ] itoContinuousMod T hBm (φ T) t := by
    filter_upwards [hYmod t ht, hzero,
      itoContinuousMod_modification hB.toIsPreBrownianReal T hBm hBc (φ T) ht]
      with ω hy hz hm
    dsimp [Z]
    rw [hz, sub_zero, hy, hm]
  have hl : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => Z t ω) :=
    ae_of_all _ fun ω => (hZc ω).comp continuous_subtype_val
  have hr : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => itoContinuousMod T hBm (φ T) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB.toIsPreBrownianReal T hBm hBc (φ T)] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
  refine ⟨⟨Z, hZc, hZa, (fun _ => sub_self _), ?_⟩⟩
  filter_upwards [indistinguishable_of_modification hl hr
    (fun t : Icc (0 : ℝ≥0) T => hmod t t.property.2)] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩

def finiteNoise (T : ℝ≥0) : FiniteNoise hB hBm hBc F x hF hx hf hK hfbound T :=
  Classical.choice (exists_finiteNoise hB hBm hBc F x hF hx hf hK hfbound T)

def integerPaths (n : ℕ) : ℝ≥0 → Ω → ℝ :=
  (finiteNoise hB hBm hBc F x hF hx hf hK hfbound n).process

local notation "Y" => integerPaths hB hBm hBc F x hF hx hf hK hfbound

theorem integerPaths_compatible (m n : ℕ) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0,
    t ≤ m → t ≤ n → Y m t ω = Y n t ω := by
  filter_upwards [(finiteNoise hB hBm hBc F x hF hx hf hK hfbound m).agrees,
    (finiteNoise hB hBm hBc F x hF hx hf hK hfbound n).agrees,
    CIRStoppedBiasNoise.coherent_ae hB hBm hBc F x hF hx hf hK hfbound] with ω hm hn hc t htm htn
  exact (hm t htm).trans ((hc m n t htm htn).trans (hn t htn).symm)

def process : ℝ≥0 → Ω → ℝ := AllTimePathGluing.process (μ := μ) Y 0

theorem process_continuous (ω : Ω) :
    Continuous (fun t => process hB hBm hBc F x hF hx hf hK hfbound t ω) :=
  AllTimePathGluing.process_continuous Y 0
    (fun n => (finiteNoise hB hBm hBc F x hF hx hf hK hfbound n).continuous) ω

theorem process_adapted : StronglyAdapted (augFiltration (μ := μ) hBm)
    (process hB hBm hBc F x hF hx hf hK hfbound) :=
  AllTimePathGluing.process_adapted hBm Y 0
    (fun n => (finiteNoise hB hBm hBc F x hF hx hf hK hfbound n).adapted)
    (integerPaths_compatible hB hBm hBc F x hF hx hf hK hfbound)

theorem process_initial (ω : Ω) : process hB hBm hBc F x hF hx hf hK hfbound 0 ω = 0 :=
  AllTimePathGluing.process_zero Y 0
    (fun n => (finiteNoise hB hBm hBc F x hF hx hf hK hfbound n).initial) ω

/-- Every finite prefix has one common event identifying this repaired process
with the original actual continuous Itô integral. -/
theorem process_agrees (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    process hB hBm hBc F x hF hx hf hK hfbound t ω = itoContinuousMod T hBm (φ T) t ω := by
  let n := AllTimePathGluing.horizonIndex T
  have hTn : T ≤ (n : ℝ≥0) := (AllTimePathGluing.lt_horizonIndex T).le
  filter_upwards [AllTimePathGluing.process_agrees Y 0
      (integerPaths_compatible hB hBm hBc F x hF hx hf hK hfbound),
    (finiteNoise hB hBm hBc F x hF hx hf hK hfbound n).agrees,
    CIRBiasIto.noise_restrict hB.toIsPreBrownianReal hBm hBc F x hF hx hf hK hfbound T n hTn]
    with ω hp hn hr t ht
  exact (hp n t (ht.trans hTn)).trans ((hn t (ht.trans hTn)).trans (hr t ht).symm)

end ItoPort.CIRContinuousBiasNoise
