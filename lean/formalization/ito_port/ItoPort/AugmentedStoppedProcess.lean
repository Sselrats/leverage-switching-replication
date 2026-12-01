import ItoPort.AugmentedStoppedIto
import ItoPort.AugmentedItoCell

/-!
# The actual continuous Itô process stopped at an augmented stopping time

The raw predictable L² input is constructed by `augStopLp` from the augmented
stopping mask. Restricting this input to `(0,t]` gives the class stopped at
`min (ρ,t)`: this is proved for the ordinary product measure before passing
back to the raw predictable trimmed measure. Actual CLM locality and the
terminal stopping theorem then give the fixed-time process identity.

Continuity upgrades those fixed-time identities to one probability-one event
for every time in the horizon, including zero. The stopping time may be
infinite. Only the port's measurable-null augmentation `augFiltration` is used;
no arbitrary usual-filtration extension or stopped-process identity is assumed.
-/

noncomputable section

namespace ItoPort.AugmentedStoppedProcess

open MeasureTheory ProbabilityTheory Filter Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open AugmentedStoppedIntegrand AugmentedItoCell StoppingApproximation
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- Capping a possibly infinite random time is continuous in deterministic time,
path by path; no measurability hypothesis is needed for this fact. -/
theorem continuous_cap (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t : ℝ≥0 => cap t ρ ω) := by
  rcases eq_or_ne (ρ ω) ⊤ with htop | hfinite
  · have heq : (fun t : ℝ≥0 => cap t ρ ω) = id :=
      funext (fun t => cap_of_top t ρ htop)
    rw [heq]
    exact continuous_id
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hfinite
    simpa only [cap_of_coe _ ρ hs.symm] using
      (continuous_const.min continuous_id : Continuous (fun t : ℝ≥0 => min s t))

/-- The finite cap retains exactly the two inequalities defining a stopped mask. -/
theorem le_cap_iff (s t : ℝ≥0) (ρ : Ω → WithTop ℝ≥0) (ω : Ω) :
    s ≤ cap t ρ ω ↔ (s : WithTop ℝ≥0) ≤ ρ ω ∧ s ≤ t := by
  rw [← WithTop.coe_le_coe, coe_cap, le_min_iff, WithTop.coe_le_coe]

variable [IsProbabilityMeasure μ]

/-- Deterministic restriction of the stopped raw input agrees with stopping the
original input at the smaller deterministic cap. -/
theorem cellClass_augStopLp_cap (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {t : ℝ≥0} (ht : t ≤ T) :
    cellClass T 0 t hBmeas
      (augStopLp T hBmeas (cap T ρ)
        (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ) =
      augStopLp T hBmeas (cap t ρ)
        (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) t hρ) φ := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBmeas).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  have htime : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [cellClass_ae_eq_product T 0 t bot_le hBmeas
      (augStopLp T hBmeas (cap T ρ)
        (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ),
    coeFn_augStopLp T hBmeas (cap T ρ)
      (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ,
    coeFn_augStopLp T hBmeas (cap t ρ)
      (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) t hρ) φ,
    htime] with z hcell hlarge hsmall hz
  rw [hcell, hsmall]
  by_cases hzt : z.1 ≤ t
  · rw [indicator_of_mem (show z.1 ∈ Ioc 0 t from ⟨hz.1, hzt⟩), hlarge]
    simp only [StoppedIntegrandLimit.mask_eq_if, le_cap_iff, hzt,
      hzt.trans ht, and_true]
  · have hcap : ¬ z.1 ≤ cap t ρ z.2 := fun h => hzt (h.trans (cap_le t ρ z.2))
    simp [indicator_of_notMem (fun h : z.1 ∈ Ioc 0 t => hzt h.2),
      StoppedIntegrandLimit.mask_eq_if, hcap]

/-- The actual L² process at `t` is the terminal integral of the smaller stopped
input. This is an equality of L² classes, before any representative is chosen. -/
theorem itoProcess_augStopLp_cap (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t)) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {t : ℝ≥0} (ht : t ≤ T) :
    itoProcessCLM hB T t hBmeas
      (augStopLp T hBmeas (cap T ρ)
        (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ) =
      itoIntegralCLM_T hB T hBmeas
        (augStopLp T hBmeas (cap t ρ)
          (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) t hρ) φ) := by
  rw [← cellClass_augStopLp_cap T hBmeas hρ φ ht,
    itoIntegral_cellClass hB T 0 t bot_le ht hBmeas,
    itoProcessCLM_zero_time, sub_zero]

/-- Fixed-time equality of actual continuous representatives follows from the
class identity and the proved terminal augmented stopping theorem. -/
theorem continuousMod_augStopLp_cap_at (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω => itoContinuousMod T hBmeas
      (augStopLp T hBmeas (cap T ρ)
        (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ) t ω) =ᵐ[μ]
      fun ω => itoContinuousMod T hBmeas φ (cap t ρ ω) ω := by
  have hmod := itoContinuousMod_modification hB T hBmeas hBcont
    (augStopLp T hBmeas (cap T ρ)
      (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ) ht
  rw [itoProcess_augStopLp_cap hB T hBmeas hρ φ ht] at hmod
  exact hmod.trans (AugmentedStoppedIto.integral_augStopLp hB T hBmeas hBcont
    (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) t hρ)
    (fun ω => (cap_le t ρ ω).trans ht) φ)

/-- On one probability-one event, the continuous Itô representative of the
actual stopped input equals the original representative at the stopped time,
simultaneously for every `t ≤ T`. In particular, subsequent random evaluations
within the horizon do not select new exceptional events. -/
theorem continuousMod_augStopLp_cap (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω)) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime (augFiltration (μ := μ) hBmeas) ρ)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
      itoContinuousMod T hBmeas
        (augStopLp T hBmeas (cap T ρ)
          (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ) t ω =
        itoContinuousMod T hBmeas φ (cap t ρ ω) ω := by
  have hleft : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      itoContinuousMod T hBmeas
        (augStopLp T hBmeas (cap T ρ)
          (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont
      (augStopLp T hBmeas (cap T ρ)
        (cap_isStoppingTime (augFiltration (μ := μ) hBmeas) T hρ) φ)] with ω hω
    exact hω.comp_continuous continuous_subtype_val (fun t => t.property)
  have hright : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T =>
      itoContinuousMod T hBmeas φ (cap t ρ ω) ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBmeas hBcont φ] with ω hω
    exact hω.comp_continuous ((continuous_cap ρ ω).comp continuous_subtype_val)
      (fun t => ⟨bot_le, (cap_le t ρ ω).trans t.property.2⟩)
  have he := indistinguishable_of_modification hleft hright
    (fun t : Icc (0 : ℝ≥0) T =>
      continuousMod_augStopLp_cap_at hB T hBmeas hBcont hρ φ t.property.2)
  filter_upwards [he] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩

end ItoPort.AugmentedStoppedProcess
