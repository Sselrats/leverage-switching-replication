import ItoPort.CompactItoFormula
import ItoPort.HorizonRestriction
import ItoPort.CIRStoppingOccupation

/-!
# Stopped square identity in a supplied Brownian filtration

A compact, continuous pure Itô state is supplied through its actual raw-class
integral equation. Its square formula, and then its stopped energy identity,
are derived. No square martingale or stopped-isometry conclusion is an input.
This is the bounded localization producer for stopping times in a filtration
larger than the augmented natural filtration.
-/

noncomputable section
namespace ItoPort.FilteredStoppedSquare
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoLocalMartingale
open MathFin.ItoIntegralProcessContinuousModification
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}
  {hBm : ∀ t, Measurable (B t)}

/-- Actual bounded pure-Itô data. The equation uses the existing raw integral;
its squared formula is deliberately absent from the fields. -/
structure Data (hBm : ∀ t, Measurable (B t)) where
  state : ℝ≥0 → Ω → ℝ
  coefficient : ℝ≥0 → Ω → ℝ
  adapted : StronglyAdapted (augFiltration (μ := μ) hBm) state
  continuous : ∀ ω, Continuous (fun t => state t ω)
  initial : ∀ ω, state 0 ω = 0
  coefficient_adapted : StronglyAdapted (augFiltration (μ := μ) hBm) coefficient
  coefficient_left : ∀ ω, IsLeftContinuous (fun t => coefficient t ω)
  stateBound : ℝ
  coefficientBound : ℝ
  stateBound_nonneg : 0 ≤ stateBound
  coefficientBound_nonneg : 0 ≤ coefficientBound
  state_bound : ∀ t ω, |state t ω| ≤ stateBound
  coefficient_bound : ∀ t ω, |coefficient t ω| ≤ coefficientBound
  equation : ∀ T : ℝ≥0, ∀ᵐ ω ∂μ, ∀ t ≤ T,
    state t ω = itoContinuousMod T hBm
      (coefficientClass T hBm coefficient coefficient_adapted coefficient_left
        (fun t _ ω => coefficient_bound t ω)) t ω

variable (D : Data (μ := μ) hBm)

def squareCoefficient (t : ℝ≥0) (ω : Ω) : ℝ :=
  2 * D.state t ω * D.coefficient t ω

theorem squareCoefficient_adapted :
    StronglyAdapted (augFiltration (μ := μ) hBm) (squareCoefficient D) :=
  fun t => (stronglyMeasurable_const.mul (D.adapted t)).mul (D.coefficient_adapted t)

theorem squareCoefficient_left (ω : Ω) :
    IsLeftContinuous (fun t => squareCoefficient D t ω) :=
  fun t => ((continuous_const.mul (D.continuous ω)).continuousAt.continuousWithinAt).mul
    (D.coefficient_left ω t)

theorem squareCoefficient_bound (t : ℝ≥0) (ω : Ω) :
    |squareCoefficient D t ω| ≤ 2 * D.stateBound * D.coefficientBound := by
  unfold squareCoefficient
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (D.state_bound t ω) (by norm_num))
    (D.coefficient_bound t ω) (abs_nonneg _) (mul_nonneg (by norm_num) D.stateBound_nonneg)

def squareClass (T : ℝ≥0) : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBm) :=
  coefficientClass T hBm (squareCoefficient D) (squareCoefficient_adapted D)
    (squareCoefficient_left D) (fun t _ ω => squareCoefficient_bound D t ω)

theorem squareClass_coe (T : ℝ≥0) :
    ⇑(squareClass D T) =ᵐ[(timeMeasure_T T).prod μ] Function.uncurry (squareCoefficient D) :=
  coefficientClass_ae_eq T hBm _ _ _ _

theorem squareClass_restrict (a T : ℝ≥0) (haT : a ≤ T) :
    HorizonRestriction.restrict a T haT hBm (squareClass D T) = squareClass D a := by
  apply Lp.ext
  apply ae_eq_trim_of_measurable (natFiltration hBm).predictable_le_prod
    (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
  refine (HorizonRestriction.restrict_coeFn_product a T haT hBm _).trans ?_
  exact ((Measure.absolutelyContinuous_of_le
    (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right haT) le_rfl) le_rfl)).ae_eq
      (squareClass_coe D T)).trans (squareClass_coe D a).symm

theorem squareNoise_restrict (hB : IsPreBrownianReal B μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (a T : ℝ≥0) (haT : a ≤ T) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ a →
      itoContinuousMod a hBm (squareClass D a) t ω =
        itoContinuousMod T hBm (squareClass D T) t ω := by
  simpa only [squareClass_restrict D a T haT] using
    HorizonRestriction.itoContinuousMod_restrict hB a T haT hBm hBc (squareClass D T)

private theorem first_deriv_square : deriv (fun y : ℝ => y ^ 2) = fun y => 2 * y := by
  funext y
  simp

private theorem second_deriv_square : iteratedDeriv 2 (fun y : ℝ => y ^ 2) = fun _ => 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, first_deriv_square]
  funext y
  simp

/-- The actual compact Itô formula specializes to the square, with its
constructed noise identified by its genuine raw coefficient. -/
theorem terminal_square (hB : IsPreBrownianReal B μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, D.state T ω ^ 2 =
      (∫ s, D.coefficient s ω ^ 2 ∂timeMeasure_T T) +
        itoContinuousMod T hBm (squareClass D T) T ω := by
  have hzero : StronglyAdapted (augFiltration (μ := μ) hBm) (fun _ _ => (0 : ℝ)) :=
    fun _ => stronglyMeasurable_const
  obtain ⟨ψ, hψ, he⟩ := CompactItoFormula.terminal_formula hB T hBm hBc
    isOpen_univ (show ContDiffOn ℝ 2 (fun y : ℝ => y ^ 2) univ from
      (show ContDiff ℝ 2 (fun y : ℝ => y ^ 2) by fun_prop).contDiffOn)
    (a := -D.stateBound) (b := D.stateBound) (subset_univ _)
    D.state (fun _ _ => 0) D.coefficient 0 D.adapted D.continuous
    (fun t ω => abs_le.mp (D.state_bound t ω)) hzero
    (fun _ _ => continuous_const.continuousWithinAt) D.coefficient_adapted
    D.coefficient_left (Kβ := 0) (by norm_num) D.coefficientBound_nonneg
    (fun _ _ _ => by simp) (fun t _ ω => D.coefficient_bound t ω) (by
      filter_upwards [D.equation T] with ω hω t ht
      simpa only [DriftQuadraticVariation.drift, integral_zero, zero_add] using hω t ht)
  have heq : ψ = squareClass D T := by
    apply Lp.ext
    apply ae_eq_trim_of_measurable (natFiltration hBm).predictable_le_prod
      (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable
    simp only [first_deriv_square] at hψ
    exact hψ.trans (squareClass_coe D T).symm
  rw [heq] at he
  filter_upwards [he] with ω hω
  simpa only [first_deriv_square, second_deriv_square, D.initial, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, zero_add, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul] using hω

def bracket (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s, D.coefficient s ω ^ 2 ∂timeMeasure_T t

theorem coefficient_measurable : Measurable (Function.uncurry D.coefficient) :=
  (CIRPredictable.stronglyMeasurable_uncurry
    (D.coefficient_adapted.isStronglyPredictable_of_leftContinuous D.coefficient_left)).measurable

theorem coefficient_sq_path_integrable (T : ℝ≥0) (ω : Ω) :
    Integrable (fun s => D.coefficient s ω ^ 2) (timeMeasure_T T) := by
  apply DriftQuadraticVariation.integrable_of_bounded (K := D.coefficientBound ^ 2)
    (((coefficient_measurable D).comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun s => by
    change |D.coefficient s ω ^ 2| ≤ D.coefficientBound ^ 2
    rw [abs_pow, sq_abs]
    nlinarith [D.coefficient_bound s ω, abs_nonneg (D.coefficient s ω),
      D.coefficientBound_nonneg, sq_abs (D.coefficient s ω)]

theorem bracket_continuous (ω : Ω) : Continuous (fun t => bracket D t ω) := by
  have hl : LipschitzWith ⟨D.coefficientBound ^ 2, sq_nonneg _⟩ (fun t => bracket D t ω) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    change dist (bracket D a ω) (bracket D b ω) ≤ D.coefficientBound ^ 2 * dist a b
    have hm (T : ℝ≥0) : AEStronglyMeasurable (fun s => D.coefficient s ω ^ 2) (timeMeasure_T T) :=
      (coefficient_sq_path_integrable D T ω).aestronglyMeasurable
    have hb (T : ℝ≥0) : ∀ᵐ s ∂timeMeasure_T T,
        |D.coefficient s ω ^ 2| ≤ D.coefficientBound ^ 2 := ae_of_all _ fun s => by
      rw [abs_pow, sq_abs]
      nlinarith [D.coefficient_bound s ω, abs_nonneg (D.coefficient s ω),
        D.coefficientBound_nonneg, sq_abs (D.coefficient s ω)]
    rcases le_total a b with hab | hba
    · simpa only [bracket, DriftQuadraticVariation.drift, Real.dist_eq, NNReal.dist_eq, NNReal.coe_mk,
        abs_sub_comm (a : ℝ) b, abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)),
        abs_sub_comm (∫ s, D.coefficient s ω ^ 2 ∂timeMeasure_T a)] using
        DriftQuadraticVariation.abs_drift_sub_le hab le_rfl (hm b) (hb b)
    · simpa only [bracket, DriftQuadraticVariation.drift, Real.dist_eq, NNReal.dist_eq, NNReal.coe_mk,
        abs_of_nonneg (sub_nonneg.mpr (show (b : ℝ) ≤ a from hba))] using
        DriftQuadraticVariation.abs_drift_sub_le hba le_rfl (hm a) (hb a)
  exact hl.continuous

/-- One event carries the square formula at every horizon time. -/
theorem square_formula (hB : IsPreBrownianReal B μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → D.state t ω ^ 2 = bracket D t ω +
      itoContinuousMod T hBm (squareClass D T) t ω := by
  have hl : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => D.state t ω ^ 2) :=
    ae_of_all _ fun ω => ((D.continuous ω).pow 2).comp continuous_subtype_val
  have hr : ∀ᵐ ω ∂μ, Continuous (fun t : Icc (0 : ℝ≥0) T => bracket D t ω +
      itoContinuousMod T hBm (squareClass D T) t ω) := by
    filter_upwards [itoContinuousMod_continuousOn hB T hBm hBc (squareClass D T)] with ω hω
    exact ((bracket_continuous D ω).comp continuous_subtype_val).add
      (hω.comp_continuous continuous_subtype_val (fun t => t.property))
  have he := indistinguishable_of_modification hl hr (fun t : Icc (0 : ℝ≥0) T => by
    filter_upwards [terminal_square D hB hBc t,
      squareNoise_restrict D hB hBc t T t.property.2] with ω he hn
    simpa only [bracket, hn t le_rfl] using he)
  filter_upwards [he] with ω hω t ht
  exact hω ⟨t, bot_le, ht⟩

/-- The supplied-filtration stopping time is evaluated only in a proved
common-event square identity. Centering follows from actual optional sampling. -/
theorem capped_square_identity {𝓕 : Filtration ℝ≥0 mΩ}
    (hB : IsFilteredPreBrownian B 𝓕 μ)
    (hBc : ∀ ω, Continuous (fun t => B t ω)) (hnull : nullsAlg mΩ μ ≤ 𝓕 0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (T : ℝ≥0) :
    Integrable (fun ω => D.state (StoppingApproximation.cap T τ ω) ω ^ 2) μ ∧
    Integrable (fun ω => bracket D (StoppingApproximation.cap T τ ω) ω) μ ∧
    (∫ ω, D.state (StoppingApproximation.cap T τ ω) ω ^ 2 ∂μ) =
      ∫ ω, bracket D (StoppingApproximation.cap T τ ω) ω ∂μ := by
  have hc := StoppingTimeFiniteMean.measurable_cap
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl) T
  have hsm := (CIRPredictable.stronglyMeasurable_uncurry
    (CIRPredictable.state_stronglyPredictable D.adapted D.continuous)).measurable
  have hi : Integrable (fun ω => D.state (StoppingApproximation.cap T τ ω) ω ^ 2) μ := by
    apply (integrable_const (D.stateBound ^ 2)).mono'
      ((hsm.comp (hc.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      change |D.state (StoppingApproximation.cap T τ ω) ω ^ 2| ≤ D.stateBound ^ 2
      rw [abs_pow, sq_abs]
      nlinarith [D.state_bound (StoppingApproximation.cap T τ ω) ω,
        abs_nonneg (D.state (StoppingApproximation.cap T τ ω) ω), D.stateBound_nonneg,
        sq_abs (D.state (StoppingApproximation.cap T τ ω) ω)]
  have hn := CIRStoppingOccupation.capped_noise_integrable_centered hB hBm hBc hnull hτ T
    (squareClass D T)
  have he : (fun ω => bracket D (StoppingApproximation.cap T τ ω) ω) =ᵐ[μ]
      fun ω => D.state (StoppingApproximation.cap T τ ω) ω ^ 2 -
        itoContinuousMod T hBm (squareClass D T) (StoppingApproximation.cap T τ ω) ω := by
    filter_upwards [square_formula D hB.toIsPreBrownianReal hBc T] with ω hω
    have h := hω _ (StoppingApproximation.cap_le T τ ω)
    linarith
  refine ⟨hi, (hi.sub hn.1).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hi hn.1, hn.2, sub_zero]

end ItoPort.FilteredStoppedSquare
