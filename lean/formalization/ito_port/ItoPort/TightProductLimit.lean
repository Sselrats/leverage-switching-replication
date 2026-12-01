import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import ItoPort.DriftQuadraticVariation

/-!
# Products of a vanishing factor and a first-moment bounded factor

A uniform bound for the genuine integrals of nonnegative `Q i` gives a
uniform Markov tail bound. Combining this with convergence of `A i` in
measure proves convergence of `A i * Q i` in measure. Independence and
pathwise eventual boundedness of `Q i` are not required.

This is the probabilistic replacement for a deterministic Taylor-remainder
argument that assumes bounded realized quadratic variation along every
partition in the sequence.
-/

noncomputable section

namespace ItoPort.TightProductLimit

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

private theorem measureReal_mono_ae {s t : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

omit [IsFiniteMeasure μ] in
/-- Markov's tail estimate uses a genuine finite first moment. -/
theorem measureReal_ge_le_integral_div {Q : Ω → ℝ}
    (hQ : Integrable Q μ) (hQnonneg : ∀ᵐ ω ∂μ, 0 ≤ Q ω)
    {r : ℝ} (hr : 0 < r) :
    μ.real {ω | r ≤ Q ω} ≤ (∫ ω, Q ω ∂μ) / r := by
  apply (le_div_iff₀ hr).2
  simpa only [mul_comm] using mul_meas_ge_le_integral_of_nonneg hQnonneg hQ r

/-- The actual epsilon split behind the tight-product argument. No
measurability or integrability of the product is needed for this tail bound. -/
theorem product_tail_bound (A Q : Ω → ℝ)
    (hQ : Integrable Q μ) (hQnonneg : ∀ᵐ ω ∂μ, 0 ≤ Q ω)
    {ε r : ℝ} (hr : 0 < r) :
    μ.real {ω | ε ≤ |A ω * Q ω|} ≤
      μ.real {ω | ε / r ≤ |A ω|} + (∫ ω, Q ω ∂μ) / r := by
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | ε ≤ |A ω * Q ω|} →
      ω ∈ {ω | ε / r ≤ |A ω|} ∪ {ω | r ≤ Q ω} := by
    filter_upwards [hQnonneg] with ω hω
    intro hp
    by_cases hA : ε / r ≤ |A ω|
    · exact Or.inl hA
    by_cases hQr : r ≤ Q ω
    · exact Or.inr hQr
    have hAr : |A ω| * r < ε := (lt_div_iff₀ hr).1 (lt_of_not_ge hA)
    have hprod : |A ω| * Q ω ≤ |A ω| * r :=
      mul_le_mul_of_nonneg_left (le_of_not_ge hQr) (abs_nonneg _)
    have hp' : ε ≤ |A ω| * Q ω := by
      simpa only [mem_ofPred_eq, abs_mul, abs_of_nonneg hω] using hp
    exact False.elim ((not_lt_of_ge hp') (hprod.trans_lt hAr))
  calc
    _ ≤ μ.real ({ω | ε / r ≤ |A ω|} ∪ {ω | r ≤ Q ω}) :=
      measureReal_mono_ae hsub
    _ ≤ μ.real {ω | ε / r ≤ |A ω|} + μ.real {ω | r ≤ Q ω} :=
      measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl (measureReal_ge_le_integral_div hQ hQnonneg hr)

/-- A factor converging to zero in measure times a nonnegative family with
uniformly bounded genuine first moments also converges to zero in measure.
The index filter is arbitrary. -/
theorem mul_tendstoInMeasure_of_integral_bound
    {l : Filter ι} (A Q : ι → Ω → ℝ)
    (hA : TendstoInMeasure μ A l 0)
    (hQ : ∀ i, Integrable (Q i) μ)
    (hQnonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Q i ω)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, (∫ ω, Q i ω ∂μ) ≤ C) :
    TendstoInMeasure μ (fun i ω => A i ω * Q i ω) l 0 := by
  apply tendstoInMeasure_iff_measureReal_norm.2
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  apply Metric.tendsto_nhds.2
  intro η hη
  let r : ℝ := 2 * (C + 1) / η
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r * (η / 2) = C + 1 := by
    dsimp [r]
    field_simp
  have hCr : C / r < η / 2 := by
    apply (div_lt_iff₀ hr).2
    nlinarith
  have hAr : Tendsto (fun i => μ.real {ω | ε / r ≤ |A i ω|}) l (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.1 hA) (ε / r) (div_pos hε hr)
  filter_upwards [hAr.eventually (gt_mem_nhds (half_pos hη))] with i hi
  have htail := product_tail_bound (A i) (Q i) (hQ i) (hQnonneg i) (ε := ε) hr
  have hmoment : (∫ ω, Q i ω ∂μ) / r ≤ C / r :=
    div_le_div_of_nonneg_right (hbound i) hr.le
  have hfinal : μ.real {ω | ε ≤ |A i ω * Q i ω|} < η := by
    linarith
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hfinal

/-- The almost-everywhere version for sequences. The measurable vanishing
factor gives convergence in measure before the first-moment argument. -/
theorem mul_tendstoInMeasure_of_ae_tendsto
    (A Q : ℕ → Ω → ℝ) (hAm : ∀ n, AEStronglyMeasurable (A n) μ)
    (hA : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 0))
    (hQ : ∀ n, Integrable (Q n) μ)
    (hQnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Q n ω)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n, (∫ ω, Q n ω ∂μ) ≤ C) :
    TendstoInMeasure μ (fun n ω => A n ω * Q n ω) atTop 0 :=
  mul_tendstoInMeasure_of_integral_bound A Q
    (tendstoInMeasure_of_tendsto_ae hAm hA) hQ hQnonneg hC hbound

/-- A.e. absolute domination preserves convergence to zero in measure. -/
theorem tendstoInMeasure_zero_of_abs_le
    {l : Filter ι} (R S : ι → Ω → ℝ)
    (hS : TendstoInMeasure μ S l 0)
    (hdom : ∀ i, ∀ᵐ ω ∂μ, |R i ω| ≤ |S i ω|) :
    TendstoInMeasure μ R l 0 := by
  apply tendstoInMeasure_iff_measureReal_norm.2
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  have hlim : Tendsto (fun i => μ.real {ω | ε ≤ |S i ω|}) l (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.1 hS) ε hε
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hlim
  intro i
  apply measureReal_mono_ae
  filter_upwards [hdom i] with ω hω
  exact fun h => h.trans hω

/-- A genuine Taylor-type residual dominated by a small factor times a
first-moment bounded nonnegative family tends to zero in measure. -/
theorem residual_tendstoInMeasure_of_integral_bound
    {l : Filter ι} (R A Q : ι → Ω → ℝ)
    (hA : TendstoInMeasure μ A l 0)
    (hQ : ∀ i, Integrable (Q i) μ)
    (hQnonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Q i ω)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, (∫ ω, Q i ω ∂μ) ≤ C)
    (hdom : ∀ i, ∀ᵐ ω ∂μ, |R i ω| ≤ |A i ω| * Q i ω) :
    TendstoInMeasure μ R l 0 := by
  apply tendstoInMeasure_zero_of_abs_le R (fun i ω => A i ω * Q i ω)
    (mul_tendstoInMeasure_of_integral_bound A Q hA hQ hQnonneg hC hbound)
  intro i
  filter_upwards [hdom i, hQnonneg i] with ω hd hq
  simpa only [abs_mul, abs_of_nonneg hq] using hd

/-- Squared domination is sufficient for convergence in measure. This
form is convenient after a finite Cauchy--Schwarz estimate. -/
theorem tendstoInMeasure_zero_of_sq_le_abs
    {l : Filter ι} (R S : ι → Ω → ℝ)
    (hS : TendstoInMeasure μ S l 0)
    (hdom : ∀ i, ∀ᵐ ω ∂μ, R i ω ^ 2 ≤ |S i ω|) :
    TendstoInMeasure μ R l 0 := by
  apply tendstoInMeasure_iff_measureReal_norm.2
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  have hlim : Tendsto (fun i => μ.real {ω | ε ^ 2 ≤ |S i ω|}) l (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.1 hS) (ε ^ 2) (sq_pos_of_pos hε)
  apply squeeze_zero (fun _ => measureReal_nonneg) _ hlim
  intro i
  apply measureReal_mono_ae
  filter_upwards [hdom i] with ω hω
  intro hεR
  have hsq : ε ^ 2 ≤ R i ω ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ hε.le (abs_nonneg _)).2 hεR
  exact hsq.trans hω

/-- A squared cross-term estimate `R² ≤ |A| Q` needs only a bounded first
moment for `Q`; no pathwise boundedness of the realized quadratic variation
is hidden in the conclusion. -/
theorem square_residual_tendstoInMeasure_of_integral_bound
    {l : Filter ι} (R A Q : ι → Ω → ℝ)
    (hA : TendstoInMeasure μ A l 0)
    (hQ : ∀ i, Integrable (Q i) μ)
    (hQnonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ Q i ω)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, (∫ ω, Q i ω ∂μ) ≤ C)
    (hdom : ∀ i, ∀ᵐ ω ∂μ, R i ω ^ 2 ≤ |A i ω| * Q i ω) :
    TendstoInMeasure μ R l 0 := by
  apply tendstoInMeasure_zero_of_sq_le_abs R (fun i ω => A i ω * Q i ω)
    (mul_tendstoInMeasure_of_integral_bound A Q hA hQ hQnonneg hC hbound)
  intro i
  filter_upwards [hdom i, hQnonneg i] with ω hd hq
  simpa only [abs_mul, abs_of_nonneg hq] using hd

/-- Finite weighted drift/noise cross sums converge in measure when the first
sum of squares vanishes in measure and the second has a uniformly bounded
genuine first moment. The cross-term inequality is derived by finite
Cauchy--Schwarz, not assumed. -/
theorem weighted_cross_tendstoInMeasure_of_integral_bound
    {l : Filter ι} (n : ι → ℕ)
    (H d z : (i : ι) → Fin (n i) → Ω → ℝ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hH : ∀ i, ∀ᵐ ω ∂μ, ∀ j, |H i j ω| ≤ L)
    (hd : TendstoInMeasure μ (fun i ω => ∑ j : Fin (n i), d i j ω ^ 2) l 0)
    (hz : ∀ i, Integrable (fun ω => ∑ j : Fin (n i), z i j ω ^ 2) μ)
    (hbound : ∀ i, (∫ ω, ∑ j : Fin (n i), z i j ω ^ 2 ∂μ) ≤ C) :
    TendstoInMeasure μ
      (fun i ω => ∑ j : Fin (n i), H i j ω * d i j ω * z i j ω) l 0 := by
  apply square_residual_tendstoInMeasure_of_integral_bound
    (fun i ω => ∑ j : Fin (n i), H i j ω * d i j ω * z i j ω)
    (fun i ω => ∑ j : Fin (n i), d i j ω ^ 2)
    (fun i ω => L ^ 2 * ∑ j : Fin (n i), z i j ω ^ 2) hd
    (fun i => (hz i).const_mul (L ^ 2))
    (fun i => Eventually.of_forall fun ω =>
      mul_nonneg (sq_nonneg L) (Finset.sum_nonneg fun j _ => sq_nonneg _))
    (mul_nonneg (sq_nonneg L) hC)
  · intro i
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hbound i) (sq_nonneg L)
  · intro i
    filter_upwards [hH i] with ω hω
    have hdnonneg : 0 ≤ ∑ j : Fin (n i), d i j ω ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [abs_of_nonneg hdnonneg]
    calc
      _ ≤ L ^ 2 * (∑ j : Fin (n i), d i j ω ^ 2) *
          ∑ j : Fin (n i), z i j ω ^ 2 :=
        DriftQuadraticVariation.weighted_cross_sum_sq_le
          (fun j => H i j ω) (fun j => d i j ω) (fun j => z i j ω) hL hω
      _ = _ := by ring

end ItoPort.TightProductLimit
