import ItoPort.SublinearSurvivalLimit
import ItoPort.CIRMomentBootstrap

/-!+# Centering a finite-time exhaustion with a genuine second-moment bound

The approximants agree with the stopped terminal value once their integer
horizon exceeds a finite random time. A uniform second-moment estimate yields
the terminal L² property by Fatou. An epsilon-quadratic estimate on the
disappearing survival event then gives L¹ convergence and preserves centering.
No uniform-integrability premise is assumed.
-/

noncomputable section
namespace ItoPort.StoppedL2Limit
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem memLp_and_centered {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hZ : ∀ n, MemLp (Z n) 2 μ) {C : ℝ}
    (hbound : ∀ n, (∫ ω, Z n ω ^ 2 ∂μ) ≤ C)
    (hzero : ∀ n, (∫ ω, Z n ω ∂μ) = 0)
    (hagree : ∀ᵐ ω ∂μ, ∀ n : ℕ, τ ω ≤ n → Z n ω = Y ω) :
    MemLp Y 2 μ ∧ (∫ ω, Y ω ^ 2 ∂μ) ≤ C ∧
      Tendsto (fun n => ∫ ω, |Z n ω - Y ω| ∂μ) atTop (𝓝 0) ∧
      (∫ ω, Y ω ∂μ) = 0 := by
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hfinite, hagree] with ω hf ha
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hf
    obtain ⟨n, hn⟩ := exists_nat_ge s
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have ht : τ ω ≤ (m : ℝ≥0∞) := by
      rw [← hs]
      exact WithTop.coe_le_coe.mpr (hn.trans (Nat.cast_le.mpr hm))
    exact (ha m ht).symm
  have hsq := CIRMomentBootstrap.integrable_and_mean_le_of_nonneg_limit
    (fun n => (hZ n).integrable_sq) (fun n => ae_of_all _ fun ω => sq_nonneg (Z n ω))
    hbound (ae_of_all _ fun ω => sq_nonneg (Y ω))
    (hconv.mono fun ω hω => hω.pow 2)
  have hYm : AEStronglyMeasurable Y μ :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hZ n).aestronglyMeasurable) hconv
  have hY : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hYm).mpr hsq.1
  let Q : ℕ → Ω → ℝ := fun n ω => 2 * Z n ω ^ 2 + 2 * Y ω ^ 2
  have hQi n : Integrable (Q n) μ :=
    ((hZ n).integrable_sq.const_mul 2).add (hsq.1.const_mul 2)
  have hDi n : Integrable (fun ω => |Z n ω - Y ω|) μ :=
    ((hZ n).integrable (by norm_num) |>.sub (hY.integrable (by norm_num))).abs
  have hQmean n : (∫ ω, Q n ω ∂μ) ≤ 4 * C := by
    change (∫ ω, 2 * Z n ω ^ 2 + 2 * Y ω ^ 2 ∂μ) ≤ 4 * C
    rw [integral_add ((hZ n).integrable_sq.const_mul 2) (hsq.1.const_mul 2),
      integral_const_mul, integral_const_mul]
    linarith [hbound n, hsq.2]
  have hlim : Tendsto (fun n => ∫ ω, |Z n ω - Y ω| ∂μ) atTop (𝓝 0) := by
    apply SublinearSurvivalLimit.integral_tendsto_zero hτ hfinite hQi hDi
      (fun n => ae_of_all _ fun ω => abs_nonneg (Z n ω - Y ω)) hQmean
    intro ε hε
    refine ⟨1 / ε, by positivity, fun n => ?_⟩
    filter_upwards [hagree] with ω hω
    by_cases ht : (n : ℝ≥0∞) < τ ω
    · have hsurv : SublinearSurvivalLimit.survival τ n ω = 1 := by
        simp [SublinearSurvivalLimit.survival, ht]
      rw [hsurv, mul_one]
      have hd : (Z n ω - Y ω) ^ 2 ≤ Q n ω := by
        dsimp [Q]
        nlinarith [sq_nonneg (Z n ω + Y ω)]
      have habs : |Z n ω - Y ω| ^ 2 = (Z n ω - Y ω) ^ 2 := sq_abs _
      have hs := sq_nonneg (ε * |Z n ω - Y ω| - 1)
      have hmul := mul_le_mul_of_nonneg_left hd (sq_nonneg ε)
      have he : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
      have ha := abs_nonneg (Z n ω - Y ω)
      nlinarith
    · have he := hω n (le_of_not_gt ht)
      simp only [he, sub_self, abs_zero, SublinearSurvivalLimit.survival,
        mem_ofPred_eq, ht, not_false_eq_true, indicator_of_notMem, mul_zero, add_zero]
      exact mul_nonneg hε.le (by dsimp [Q]; positivity)
  have habs : |∫ ω, Y ω ∂μ| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    apply Eventually.of_forall
    intro n
    have h := norm_integral_le_integral_norm (f := fun ω => Z n ω - Y ω) (μ := μ)
    rw [integral_sub ((hZ n).integrable (by norm_num)) (hY.integrable (by norm_num)),
      hzero n, zero_sub, norm_neg] at h
    simpa only [Real.norm_eq_abs] using h
  exact ⟨hY, hsq.2, hlim, abs_nonpos_iff.mp habs⟩

end ItoPort.StoppedL2Limit
