import ItoPort.ClockLp
import ItoPort.SimpleProcessClock
import MathFin.Foundations.ItoIntegralProcessContinuousModification

/-!
# Actual Itô integrals under a positive linear clock

The raw L² coefficient is transported as √κ φ(κt). Elementary Brownian
increment sums agree exactly; density extends this equality to the genuine
Itô continuous linear maps. Natural-filtration equality then gives all
fixed-time processes, and continuity upgrades to one common event.
-/
noncomputable section
namespace ItoPort.ItoClockScaling
open MeasureTheory ProbabilityTheory Filter
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure μ]
variable (hB : IsPreBrownianReal B μ) (hBm : ∀ t, Measurable (B t))
  (κ : ℝ≥0) (hk : 0 < κ) (T : ℝ≥0)

theorem clockClass_simpleAssembly (V : TBoundedSP (κ * T) hBm) :
    ClockLp.clockClass hBm κ hk T (simpleAssembly_T (μ := μ) (κ * T) hBm V) =
      simpleAssembly_T (μ := μ) T (BrownianClock.measurable hBm κ)
        (SimpleProcessClock.bounded hBm hk T V) := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable
    (natFiltration (BrownianClock.measurable hBm κ)).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  have hsrc := ae_of_ae_trim (natFiltration hBm).predictable_le_prod
    (memLp_uncurry_trim_T (μ := μ) (κ * T) hBm V.val).coeFn_toLp
  have htgt := ae_of_ae_trim (natFiltration (BrownianClock.measurable hBm κ)).predictable_le_prod
    (memLp_uncurry_trim_T (μ := μ) T (BrownianClock.measurable hBm κ)
      (SimpleProcessClock.bounded hBm hk T V).val).coeFn_toLp
  filter_upwards [ClockLp.clockClass_coeFn_product hBm κ hk T
    (simpleAssembly_T (μ := μ) (κ * T) hBm V),
    ClockMeasure.ae_eq_comp κ hk T hsrc, htgt] with z hc hs ht
  change (simpleAssembly_T (μ := μ) (κ * T) hBm V) (κ * z.1, z.2) = V.val (κ * z.1) z.2 at hs
  change (simpleAssembly_T (μ := μ) T (BrownianClock.measurable hBm κ)
    (SimpleProcessClock.bounded hBm hk T V)) z =
    (SimpleProcessClock.bounded hBm hk T V).val z.1 z.2 at ht
  rw [hc, hs, ht]
  exact (SimpleProcessClock.clock_apply hBm hk V.val z.1 z.2).symm

/-- Equality of the actual terminal L²-valued stochastic integrals. -/
theorem terminal (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    itoIntegralCLM_T (BrownianClock.isPreBrownian hB hk) T (BrownianClock.measurable hBm κ)
      (ClockLp.clockClass hBm κ hk T φ) = itoIntegralCLM_T hB (κ * T) hBm φ := by
  refine congrFun (DenseRange.equalizer (simpleAssembly_T_denseRange (μ := μ) (κ * T) hBm)
    ((itoIntegralCLM_T (BrownianClock.isPreBrownian hB hk) T
      (BrownianClock.measurable hBm κ)).comp
      (ClockLp.clockClass hBm κ hk T).toContinuousLinearMap).continuous
    (itoIntegralCLM_T hB (κ * T) hBm).continuous (funext fun V => ?_)) φ
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [clockClass_simpleAssembly, itoIntegralCLM_T_simpleAssembly_T,
    itoIntegralCLM_T_simpleAssembly_T]
  apply Lp.ext
  filter_upwards [(memLp_itoSimple (BrownianClock.isPreBrownian hB hk)
    (BrownianClock.measurable hBm κ) (SimpleProcessClock.bounded hBm hk T V).val).coeFn_toLp,
    (memLp_itoSimple hB hBm V.val).coeFn_toLp] with ω hs ht
  change (itoSimpleLp (BrownianClock.isPreBrownian hB hk) (BrownianClock.measurable hBm κ)
    (SimpleProcessClock.bounded hBm hk T V).val) ω = _ at hs
  change (itoSimpleLp hB hBm V.val) ω = _ at ht
  rw [hs, ht]
  exact congrFun (SimpleProcessClock.itoSimple_clock hBm hk V.val) ω

/-- The actual stochastic integral process follows the same clock at every time. -/
theorem process (t : ℝ≥0) (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    itoProcessCLM (BrownianClock.isPreBrownian hB hk) T t (BrownianClock.measurable hBm κ)
      (ClockLp.clockClass hBm κ hk T φ) = itoProcessCLM hB (κ * T) (κ * t) hBm φ := by
  rw [itoProcessCLM_eq_condExpL2, terminal hB hBm κ hk T,
    itoProcessCLM_eq_condExpL2]
  have hc {m n : MeasurableSpace Ω} (hm : m ≤ mΩ) (hn : n ≤ mΩ)
      (he : m = n) (ξ : Lp ℝ 2 μ) :
      ((condExpL2 ℝ ℝ hm) ξ : Lp ℝ 2 μ) = ((condExpL2 ℝ ℝ hn) ξ : Lp ℝ 2 μ) := by
    cases he
    rfl
  exact hc _ _ (BrownianClock.natural_at hBm hk t) _

include hB in
/-- One common event for all times of the finite horizon, also allowing a
constant state-unit multiplier. -/
theorem continuousMod_smul (hBc : ∀ ω, Continuous (fun t => B t ω)) (c : ℝ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) (κ * T) hBm)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      itoContinuousMod T (BrownianClock.measurable hBm κ)
        (c • ClockLp.clockClass hBm κ hk T φ) t ω =
      c * itoContinuousMod (κ * T) hBm φ (κ * t) ω := by
  have hl : ∀ᵐ ω ∂μ, Continuous (fun t : Set.Icc (0 : ℝ≥0) T =>
      itoContinuousMod T (BrownianClock.measurable hBm κ)
        (c • ClockLp.clockClass hBm κ hk T φ) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn (BrownianClock.isPreBrownian hB hk) T
      (BrownianClock.measurable hBm κ) (BrownianClock.continuous hBc κ)
      (c • ClockLp.clockClass hBm κ hk T φ)] with ω hω
    exact hω.domRestrict
  have hr : ∀ᵐ ω ∂μ, Continuous (fun t : Set.Icc (0 : ℝ≥0) T =>
      c * itoContinuousMod (κ * T) hBm φ (κ * t) ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB (κ * T) hBm hBc φ] with ω hω
    exact continuous_const.mul (hω.comp_continuous
      (continuous_const.mul continuous_subtype_val)
      (fun t => ⟨zero_le, mul_le_mul_right t.property.2 κ⟩))
  have he : ∀ t : Set.Icc (0 : ℝ≥0) T,
      (fun ω => itoContinuousMod T (BrownianClock.measurable hBm κ)
        (c • ClockLp.clockClass hBm κ hk T φ) t ω) =ᵐ[μ]
      (fun ω => c * itoContinuousMod (κ * T) hBm φ (κ * t) ω) := by
    intro t
    filter_upwards [itoContinuousMod_modification (BrownianClock.isPreBrownian hB hk) T
      (BrownianClock.measurable hBm κ) (BrownianClock.continuous hBc κ)
      (c • ClockLp.clockClass hBm κ hk T φ) t.property.2,
      itoContinuousMod_modification hB (κ * T) hBm hBc φ (mul_le_mul_right t.property.2 κ),
      Lp.coeFn_smul c (itoProcessCLM hB (κ * T) (κ * t) hBm φ)] with ω hl hr hs
    rw [hl, hr, map_smul, process hB hBm κ hk T, hs]
    rfl
  filter_upwards [indistinguishable_of_modification hl hr he] with ω hω t ht
  exact hω ⟨t, zero_le, ht⟩

end ItoPort.ItoClockScaling
