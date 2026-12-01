import ItoPort.StoppingTimeFiniteMean

/-!
# Vanishing expectations on a disappearing survival event

Uniform first moments alone do not give uniform integrability. This module
uses an explicit arbitrarily small linear bound for the terminal quantity,
with the remaining constant restricted to the survival event. Almost-sure
finiteness makes that event disappear. No uniform-integrability hypothesis or
limiting expectation is assumed.
-/

noncomputable section
namespace ItoPort.SublinearSurvivalLimit
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def survival (τ : Ω → ℝ≥0∞) (n : ℕ) : Ω → ℝ :=
  {ω | (n : ℝ≥0∞) < τ ω}.indicator (fun _ => 1)

omit [MeasurableSpace Ω] in
theorem survival_nonneg (τ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    0 ≤ survival τ n ω := by
  classical
  by_cases h : (n : ℝ≥0∞) < τ ω <;> simp [survival, h]

omit [MeasurableSpace Ω] in
theorem survival_le_one (τ : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    survival τ n ω ≤ 1 := by
  classical
  by_cases h : (n : ℝ≥0∞) < τ ω <;> simp [survival, h]

theorem survival_integrable [IsFiniteMeasure μ] {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) (n : ℕ) : Integrable (survival τ n) μ :=
  (integrable_const 1).indicator (measurableSet_lt measurable_const hτ)

theorem survival_mean_tendsto_zero [IsFiniteMeasure μ] {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫ ω, survival τ n ω ∂μ) atTop (𝓝 0) := by
  have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => survival τ n ω) atTop (𝓝 0) := by
    filter_upwards [hfinite] with ω hω
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hω
    obtain ⟨n, hn⟩ := exists_nat_ge s
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have hle : τ ω ≤ (m : ℝ≥0∞) := by
      rw [← hs]
      exact WithTop.coe_le_coe.mpr (hn.trans (Nat.cast_le.mpr hm))
    simp [survival, not_lt.mpr hle]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ : Ω => (1 : ℝ)) (fun n => (survival_integrable hτ n).aestronglyMeasurable)
    (integrable_const 1) (fun n => ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (survival_nonneg τ n ω)]
      exact survival_le_one τ n ω) hpoint

/-- An epsilon-linear estimate on surviving paths suffices; the state variables
need only a uniform first-moment bound, not uniform integrability. -/
theorem integral_tendsto_zero [IsFiniteMeasure μ] {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    {X Y : ℕ → Ω → ℝ} (hXi : ∀ n, Integrable (X n) μ)
    (hYi : ∀ n, Integrable (Y n) μ) (hYn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Y n ω)
    {M : ℝ} (hmean : ∀ n, (∫ ω, X n ω ∂μ) ≤ M)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∀ᵐ ω ∂μ, Y n ω ≤ ε * X n ω + C * survival τ n ω) :
    Tendsto (fun n : ℕ => ∫ ω, Y n ω ∂μ) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg_of_ae (hYn n))
  · intro δ hδ
    let ε := δ / (2 * (|M| + 1))
    have he : 0 < ε := div_pos hδ (by positivity)
    have heq : ε * (2 * (|M| + 1)) = δ := div_mul_cancel₀ _ (by positivity)
    have helim : ε * M < δ := by
      have hb : ε * M ≤ ε * |M| := mul_le_mul_of_nonneg_left (le_abs_self M) he.le
      nlinarith [abs_nonneg M]
    obtain ⟨C, hC, hbound⟩ := hsmall ε he
    have hlim : Tendsto (fun n : ℕ => ε * M + C * (∫ ω, survival τ n ω ∂μ))
        atTop (𝓝 (ε * M)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
        ((survival_mean_tendsto_zero hτ hfinite).const_mul C)
    filter_upwards [hlim.eventually_lt_const helim] with n hn
    have hb := integral_mono_ae (hYi n)
      (((hXi n).const_mul ε).add ((survival_integrable hτ n).const_mul C)) (hbound n)
    change (∫ ω, Y n ω ∂μ) ≤ (∫ ω, ε * X n ω + C * survival τ n ω ∂μ) at hb
    rw [integral_add ((hXi n).const_mul ε) ((survival_integrable hτ n).const_mul C),
      integral_const_mul, integral_const_mul] at hb
    exact (hb.trans (add_le_add (mul_le_mul_of_nonneg_left (hmean n) he.le) le_rfl)).trans_lt hn

end ItoPort.SublinearSurvivalLimit
