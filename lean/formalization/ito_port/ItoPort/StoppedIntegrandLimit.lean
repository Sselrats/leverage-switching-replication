import ItoPort.CIRPredictable
import MathFin.Foundations.ItoIntegralLocality

/-!
# L² convergence of actual stopped Itô integrands

The stopped integrand is the predictable bounded mask `1_{s ≤ τ}` multiplied
by the representative of an actual finite-horizon predictable `Lp ℝ 2` class.
For finite stopping times approaching `τ` from above, square dominated
convergence proves convergence of these classes, and continuity of the actual
Itô CLM gives convergence of their integrals in `L²(μ)`.

The filtration is the raw Brownian natural filtration used by `trimMeasure_T`.
Neither a stopped-process identity nor an augmentation-of-filtration bridge is
assumed or proved here. The sequence need not be monotone: approach from above
and pointwise convergence suffice. No horizon bound on the stopping times is
needed because the integrands already live on the finite horizon.
-/

noncomputable section

namespace ItoPort.StoppedIntegrandLimit

open MeasureTheory ProbabilityTheory Filter
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}

/-- The actual stopping mask, viewed as a function on time and sample space. -/
def mask (τ : Ω → ℝ≥0) (z : ℝ≥0 × Ω) : ℝ :=
  CIRPredictable.stoppingMask (fun ω => (τ ω : WithTop ℝ≥0)) z.1 z.2

/-- A coercion-free form of the finite stopping mask. -/
lemma mask_eq_if (τ : Ω → ℝ≥0) (z : ℝ≥0 × Ω) :
    mask τ z = (if z.1 ≤ τ z.2 then 1 else 0) := by
  change (if (z.1 : WithTop ℝ≥0) ≤ (τ z.2 : WithTop ℝ≥0)
    then (1 : ℝ) else 0) = _
  simp only [WithTop.coe_le_coe]

lemma mask_abs_le_one (τ : Ω → ℝ≥0) (z : ℝ≥0 × Ω) : |mask τ z| ≤ 1 := by
  simp only [mask, CIRPredictable.stoppingMask]
  split_ifs <;> norm_num

/-- The stopping-time hypothesis supplies measurability for the predictable trim. -/
theorem mask_measurable (hBmeas : ∀ t, Measurable (B t)) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0))) :
    Measurable[(natFiltration hBmeas).predictable] (mask τ) :=
  (CIRPredictable.stoppingMask_stronglyPredictable hτ).measurable

/-- An actual predictable L² class stopped by the actual bounded mask. -/
def stopLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  mulBddCLM _ (mask_measurable hBmeas hτ) (mask_abs_le_one τ) φ

/-- The stopped L² class has precisely the masked representative. -/
theorem coeFn_stopLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t)) (τ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(stopLp T hBmeas τ hτ φ) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      fun z => mask τ z * φ z :=
  coeFn_mulBddCLM _ (mask_measurable hBmeas hτ) (mask_abs_le_one τ) φ

/-- Every mask converges pointwise when finite stopping times approach from above. -/
theorem tendsto_mask {τ : Ω → ℝ≥0} {τn : ℕ → Ω → ℝ≥0}
    (habove : ∀ n ω, τ ω ≤ τn n ω)
    (hlim : ∀ ω, Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω))) (z : ℝ≥0 × Ω) :
    Tendsto (fun n => mask (τn n) z) atTop (𝓝 (mask τ z)) := by
  by_cases hz : z.1 ≤ τ z.2
  · have heq : (fun n => mask (τn n) z) = fun _ : ℕ => (1 : ℝ) := by
      funext n
      simp only [mask_eq_if, hz.trans (habove n z.2), ite_true]
    rw [heq]
    simpa only [mask_eq_if, hz, ite_true, ite_false] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  · have hlt : τ z.2 < z.1 := lt_of_not_ge hz
    have heq : (fun n => mask (τn n) z) =ᶠ[atTop] fun _ : ℕ => (0 : ℝ) := by
      filter_upwards [(hlim z.2).eventually (eventually_lt_nhds hlt)] with n hn
      simp only [mask_eq_if, not_le_of_gt hn, ite_false]
    simpa only [mask_eq_if, hz, ite_true, ite_false] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr' heq.symm

/-- The square of a difference of two masked representatives is dominated by `φ²`. -/
lemma masked_difference_sq_le (τ σ : Ω → ℝ≥0) (f : ℝ≥0 × Ω → ℝ) (z : ℝ≥0 × Ω) :
    ((mask τ z - mask σ z) * f z) ^ 2 ≤ (f z) ^ 2 := by
  have hb : (mask τ z - mask σ z) ^ 2 ≤ 1 := by
    simp only [mask, CIRPredictable.stoppingMask]
    split_ifs <;> norm_num
  rw [mul_pow]
  nlinarith [sq_nonneg (f z)]

/-- The square norm is the actual integral of the square masked difference. -/
theorem norm_stopLp_sub_sq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ σ : Ω → ℝ≥0)
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hσ : IsStoppingTime (natFiltration hBmeas) (fun ω => (σ ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ‖stopLp T hBmeas τ hτ φ - stopLp T hBmeas σ hσ φ‖ ^ 2 =
      ∫ z, ((mask τ z - mask σ z) * φ z) ^ 2
        ∂trimMeasure_T (μ := μ) T hBmeas := by
  rw [lp_two_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (stopLp T hBmeas τ hτ φ) (stopLp T hBmeas σ hσ φ),
    coeFn_stopLp T hBmeas τ hτ φ, coeFn_stopLp T hBmeas σ hσ φ] with z hsub hτz hσz
  rw [hsub, Pi.sub_apply, hτz, hσz]
  ring

/-- Square dominated convergence proves convergence in the actual predictable L² space. -/
theorem tendsto_stopLp (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0) (τn : ℕ → Ω → ℝ≥0)
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτn : ∀ n, IsStoppingTime (natFiltration hBmeas)
      (fun ω => (τn n ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (habove : ∀ n ω, τ ω ≤ τn n ω)
    (hlim : ∀ ω, Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => stopLp T hBmeas (τn n) (hτn n) φ) atTop
      (𝓝 (stopLp T hBmeas τ hτ φ)) := by
  have hmn (n : ℕ) : AEStronglyMeasurable[(natFiltration hBmeas).predictable] (mask (τn n))
      (trimMeasure_T (μ := μ) T hBmeas) :=
    (mask_measurable hBmeas (hτn n)).aestronglyMeasurable
  have hm : AEStronglyMeasurable[(natFiltration hBmeas).predictable] (mask τ) (trimMeasure_T (μ := μ) T hBmeas) :=
    (mask_measurable hBmeas hτ).aestronglyMeasurable
  have hmeas (n : ℕ) : AEStronglyMeasurable[(natFiltration hBmeas).predictable]
      (fun z => ((mask (τn n) z - mask τ z) * φ z) ^ 2)
      (trimMeasure_T (μ := μ) T hBmeas) :=
    (((hmn n).sub hm).mul (Lp.aestronglyMeasurable φ)).pow 2
  have hbound (n : ℕ) : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas,
      ‖((mask (τn n) z - mask τ z) * φ z) ^ 2‖ ≤ (φ z) ^ 2 := by
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact masked_difference_sq_le (τn n) τ φ z
  have hpoint : ∀ᵐ z ∂trimMeasure_T (μ := μ) T hBmeas,
      Tendsto (fun n => ((mask (τn n) z - mask τ z) * φ z) ^ 2) atTop (𝓝 0) := by
    filter_upwards with z
    simpa using (((tendsto_mask habove hlim z).sub
      (tendsto_const_nhds (x := mask τ z))).mul
        (tendsto_const_nhds (x := φ z))).pow 2
  have hsq : Tendsto (fun n => ∫ z, ((mask (τn n) z - mask τ z) * φ z) ^ 2
      ∂trimMeasure_T (μ := μ) T hBmeas) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun z => (φ z) ^ 2)
      hmeas (Lp.memLp φ).integrable_sq hbound hpoint
  have hn : Tendsto (fun n =>
      ‖stopLp T hBmeas (τn n) (hτn n) φ - stopLp T hBmeas τ hτ φ‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [norm_stopLp_sub_sq] using hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hn

/-- Continuity of the actual Itô CLM transfers convergence to the stochastic integrals. -/
theorem tendsto_itoIntegral_stopLp [IsProbabilityMeasure μ] (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (τ : Ω → ℝ≥0) (τn : ℕ → Ω → ℝ≥0)
    (hτ : IsStoppingTime (natFiltration hBmeas) (fun ω => (τ ω : WithTop ℝ≥0)))
    (hτn : ∀ n, IsStoppingTime (natFiltration hBmeas)
      (fun ω => (τn n ω : WithTop ℝ≥0)))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (habove : ∀ n ω, τ ω ≤ τn n ω)
    (hlim : ∀ ω, Tendsto (fun n => τn n ω) atTop (𝓝 (τ ω))) :
    Tendsto (fun n => itoIntegralCLM_T hB T hBmeas
      (stopLp T hBmeas (τn n) (hτn n) φ)) atTop
      (𝓝 (itoIntegralCLM_T hB T hBmeas (stopLp T hBmeas τ hτ φ))) :=
  ((itoIntegralCLM_T hB T hBmeas).continuous.tendsto _).comp
    (tendsto_stopLp T hBmeas τ τn hτ hτn φ habove hlim)

end ItoPort.StoppedIntegrandLimit
