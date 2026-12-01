import ItoPort.CIRStoppedLyapunov
import ItoPort.CIRLocalCoefficients
import ItoPort.PredictableAugmentation

/-!
# The actual stopped Lyapunov noise coefficient

For `V(x) = x - log x`, the coefficient is
`1_{t ≤ τ} (1 - X_{t∧τ}⁻¹) sqrt(2 X_{t∧τ}/F)`.
Its compact positive stopped range gives predictability and a genuine L² bound.
The measurable-null augmentation adapter then constructs an actual raw Itô
integrand, with integrable centered terminal integral.

No Itô formula is asserted here. Identifying the change in `V(X)` with its
generator integral plus this noise remains a separate proof obligation.
-/

noncomputable section

namespace ItoPort.CIRLyapunovNoise

open MeasureTheory ProbabilityTheory Set Filter
open CIRExitTimes CIRLocalCoefficients CIRPredictable
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open Switching.GammaLyapunov
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

def coefficient (F a b : ℝ) (X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  stoppingMask (exitTime a b X) t ω *
    ((1 - (stoppedState a b X t ω)⁻¹) * diffusion F (stoppedState a b X t ω))

def bound (F a b : ℝ) : ℝ := (1 + a⁻¹) * diffusion F b

theorem bound_nonneg {F a b : ℝ} (ha : 0 < a) : 0 ≤ bound F a b := by
  unfold bound diffusion
  positivity

theorem slope_abs_le {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) :
    |1 - y⁻¹| ≤ 1 + a⁻¹ := by
  have hy := ha.trans_le hay
  calc
    |1 - y⁻¹| ≤ |(1 : ℝ)| + |y⁻¹| := abs_sub _ _
    _ = 1 + y⁻¹ := by rw [abs_one, abs_of_pos (inv_pos.mpr hy)]
    _ ≤ 1 + a⁻¹ := by
      simpa only [one_div, add_comm] using add_le_add_left (one_div_le_one_div_of_le ha hay) 1

theorem coefficient_eq_deriv {F a b : ℝ} (ha : 0 < a)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    coefficient F a b X t ω =
      stoppingMask (exitTime a b X) t ω *
        (deriv lyapunov (stoppedState a b X t ω) *
          diffusion F (stoppedState a b X t ω)) := by
  rw [deriv_lyapunov (stoppedState_pos ha hcont (hinit ω) t)]
  rfl

theorem coefficient_stronglyPredictable (F a b : ℝ)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    IsStronglyPredictable 𝓕 (coefficient F a b X) := by
  have hs := state_stronglyPredictable
    (stoppedState_stronglyAdapted a b hX hcont) (stoppedState_continuous a b hcont)
  have hm := stoppingMask_stronglyPredictable (exitTime_isStoppingTime a b hX hcont)
  exact (hm.measurable.mul ((measurable_const.sub hs.measurable.inv).mul
    ((measurable_const.mul hs.measurable).div_const F).sqrt)).stronglyMeasurable

theorem coefficient_abs_le {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (t : ℝ≥0) (ω : Ω) :
    |coefficient F a b X t ω| ≤ bound F a b := by
  have hy := stoppedState_mem_Icc hcont (hinit ω) t
  have hd : diffusion F (stoppedState a b X t ω) ≤ diffusion F b := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy.2 (by norm_num)) hF.le
  unfold coefficient stoppingMask
  split_ifs
  · rw [one_mul, abs_mul,
      abs_of_nonneg (show 0 ≤ diffusion F (stoppedState a b X t ω) from Real.sqrt_nonneg _)]
    exact mul_le_mul (slope_abs_le ha hy.1) hd (Real.sqrt_nonneg _) (by positivity)
  · simpa only [zero_mul, abs_zero] using bound_nonneg (F := F) (b := b) ha

variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem coefficient_memLp {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    MemLp (Function.uncurry (coefficient F a b X)) 2 ((timeMeasure_T T).prod μ) := by
  apply MemLp.of_bound
    (stronglyMeasurable_uncurry (coefficient_stronglyPredictable F a b hX hcont)).aestronglyMeasurable
    (bound F a b)
  exact ae_of_all _ fun z => by
    simpa only [Real.norm_eq_abs, Function.uncurry] using
      coefficient_abs_le hF ha hcont hinit z.1 z.2

variable {B : ℝ≥0 → Ω → ℝ}

/-- A raw predictable L² class built from the literal augmented coefficient. -/
def rawClass {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hBmeas : ∀ t, Measurable (B t))
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  PredictableAugmentation.rawClass T hBmeas
    (coefficient_stronglyPredictable F a b hX hcont)
    (coefficient_memLp hF ha hX hcont hinit T)

theorem rawClass_coe {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hBmeas : ∀ t, Measurable (B t))
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    ⇑(rawClass hF ha hBmeas hX hcont hinit T) =ᵐ[(timeMeasure_T T).prod μ]
      Function.uncurry (coefficient F a b X) :=
  PredictableAugmentation.rawClass_ae_eq T hBmeas
    (coefficient_stronglyPredictable F a b hX hcont)
    (coefficient_memLp hF ha hX hcont hinit T)

variable [IsProbabilityMeasure μ]

theorem terminal_integrable_and_centered {F a b : ℝ} (hF : 0 < F) (ha : 0 < a)
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hinit : ∀ ω, X 0 ω ∈ Icc a b) (T : ℝ≥0) :
    Integrable (itoIntegralCLM_T hB T hBmeas
      (rawClass hF ha hBmeas hX hcont hinit T) : Ω → ℝ) μ ∧
    (∫ ω, itoIntegralCLM_T hB T hBmeas
      (rawClass hF ha hBmeas hX hcont hinit T) ω ∂μ) = 0 :=
  ⟨(Lp.memLp _).integrable (by norm_num),
    MathFin.ItoIntegralProcessGeneral.integral_itoIntegralCLM_T hB T hBmeas _⟩

end ItoPort.CIRLyapunovNoise
