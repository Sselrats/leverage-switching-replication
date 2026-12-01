import ItoPort.RenewalCount
import ItoPort.RenewalMarkedSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!+# The elementary renewal theorem for actual cycle starts

Lengths may vanish. Finite expectation of the actual inclusive start count is
derived from bounded truncated lengths before applying the infinite Wald
identity. No count finiteness, law of large numbers, or renewal limit is an input.
-/

noncomputable section
namespace ItoPort.RenewalCountLimit
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
open RenewalCount

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def truncated (L : ℕ → Ω → ℝ) (M : ℝ) (n : ℕ) (ω : Ω) : ℝ := min (L n ω) M

theorem norm_min_le {x M : ℝ} (hM : 0 ≤ M) : ‖min x M‖ ≤ ‖x‖ := by
  by_cases h : x ≤ M
  · simp [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), Real.norm_eq_abs, abs_of_nonneg hM,
      Real.norm_eq_abs, abs_of_nonneg (hM.trans (le_of_not_ge h))]
    exact le_of_not_ge h

theorem truncated_integrable {L : ℕ → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hL : Integrable (L 0) μ) : Integrable (truncated L M 0) μ := by
  apply hL.norm.mono' ((hL.aemeasurable.min aemeasurable_const).aestronglyMeasurable)
  exact ae_of_all _ fun ω => norm_min_le hM

theorem truncated_mean_tendsto {L : ℕ → Ω → ℝ} (hL : Integrable (L 0) μ) :
    Tendsto (fun n : ℕ => ∫ ω, truncated L n 0 ω ∂μ) atTop
      (𝓝 (∫ ω, L 0 ω ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖L 0 ω‖)
  · exact Eventually.of_forall fun n =>
      (hL.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun ω => norm_min_le (Nat.cast_nonneg n)
  · exact hL.norm
  · exact ae_of_all _ fun ω => tendsto_const_nhds.congr'
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L 0 ω))).mono
        fun n hn => (min_eq_left hn).symm)

theorem exists_positive_truncated_mean {L : ℕ → Ω → ℝ}
    (hL : Integrable (L 0) μ) (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    ∃ M : ℕ, 0 < ∫ ω, truncated L M 0 ω ∂μ :=
  ((truncated_mean_tendsto hL).eventually (eventually_gt_nhds hm)).exists

section IndependentStarts
variable [IsProbabilityMeasure μ] {L : ℕ → Ω → ℝ}
    (hL : ∀ n, Measurable (L n))
    (hind : ∀ n, IndepFun (start L n) (L n) μ)
    (hid : ∀ n, IdentDistrib (L n) (L 0) μ μ)
    (hi : Integrable (L 0) μ)
    (hnon : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)

include hL hind hid hi

theorem prefix_truncated_wald (M : ℝ) (hM : 0 ≤ M) (T : ℝ) (m : ℕ) :
    (∫ ω, prefixReward L (truncated L M) T m ω ∂μ) =
      (∫ ω, truncated L M 0 ω ∂μ) * ∫ ω, prefixCount L T m ω ∂μ := by
  have h := RenewalMarkedSum.iid_integral_prefixReward (measurable_start hL)
    (truncated_integrable hM hi)
    (fun n => (hind n).comp measurable_id (measurable_id.min measurable_const))
    (fun n => (hid n).comp (measurable_id.min measurable_const)) T m
  simpa only [RenewalMarkedSum.prefixReward, RenewalMarkedSum.prefixCount,
    RenewalMarkedSum.started, RenewalMarkedSum.startWeight, prefixReward, prefixCount,
    weight, ite_mul, one_mul, zero_mul, truncated] using h

include hnon

theorem prefix_count_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hmean : 0 < ∫ ω, truncated L M 0 ω ∂μ) (m : ℕ) :
    (∫ ω, prefixCount L T m ω ∂μ) ≤ (T + M) / (∫ ω, truncated L M 0 ω ∂μ) := by
  apply (le_div_iff₀ hmean).mpr
  rw [mul_comm, ← prefix_truncated_wald hL hind hid hi M hM T m]
  have hZ n : Integrable (truncated L M n) μ :=
    ((hid n).comp (measurable_id.min measurable_const)).integrable_iff.mpr
      (truncated_integrable hM hi)
  have hR : Integrable (prefixReward L (truncated L M) T m) μ := by
    have h := RenewalMarkedSum.prefixReward_integrable (measurable_start hL) hZ T m
    convert h using 1
    funext ω
    simp only [RenewalMarkedSum.prefixReward, RenewalMarkedSum.started,
      prefixReward, weight, ite_mul, one_mul, zero_mul]
  have hpath : ∀ᵐ ω ∂μ, prefixReward L (truncated L M) T m ω ≤ T + M := by
    filter_upwards [ae_all_iff.mpr hnon] with ω hω
    exact prefixReward_le_horizon_add hT hM hω (fun n => min_le_left _ _)
      (fun n => min_le_right _ _) m
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae hR (integrable_const (T + M)) hpath

theorem count_finite_integrable {T : ℝ} (hT : 0 ≤ T)
    (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    (∀ᵐ ω ∂μ, (indices L T ω).Finite) ∧
      Integrable (fun ω => (count L T ω : ℝ)) μ := by
  obtain ⟨M, hM⟩ := exists_positive_truncated_mean hi hm
  have h := count_finite_integrable_of_prefix_bound hL T
    (prefix_count_bound hL hind hid hi hnon (Nat.cast_nonneg M) hT hM)
  exact ⟨h.1, h.2.1⟩

theorem count_upper_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hmean : 0 < ∫ ω, truncated L M 0 ω ∂μ) :
    (∫ ω, (count L T ω : ℝ) ∂μ) ≤ (T + M) / (∫ ω, truncated L M 0 ω ∂μ) :=
  (count_finite_integrable_of_prefix_bound hL T
    (prefix_count_bound hL hind hid hi hnon hM hT hmean)).2.2.1


/-- The first start strictly beyond the horizon supplies the lower Wald bound. -/
theorem count_lower_bound {T : ℝ} (hT : 0 ≤ T)
    (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    T ≤ (∫ ω, L 0 ω ∂μ) * ∫ ω, (count L T ω : ℝ) ∂μ := by
  obtain ⟨hf, hN⟩ := count_finite_integrable hL hind hid hi hnon hT hm
  have hc : ∀ᵐ ω ∂μ, HasSum
      (fun n => RenewalMarkedSum.startWeight (start L n) T ω) (count L T ω : ℝ) :=
    hf.mono fun ω hω => count_hasSum hω
  obtain ⟨hR, hW⟩ := RenewalMarkedSum.iid_integral_started_sum
    (measurable_start hL) hi hind hid T hN hc
  have hs := RenewalMarkedSum.iid_summable_started_sum
    (measurable_start hL) hi hind hid T hN hc
  have hb : ∀ᵐ ω ∂μ, T ≤ ∑' n, RenewalMarkedSum.started (start L n) (L n) T ω := by
    filter_upwards [hf, hs, ae_all_iff.mpr hnon] with ω hω hsω hnω
    obtain ⟨m, hm⟩ := exists_prefix_length_gt hω
    apply hm.le.trans
    have hsum := hsω.sum_le_tsum (Finset.range m) (fun n _ => by
      simp only [RenewalMarkedSum.started]
      split_ifs
      · exact hnω n
      · exact le_rfl)
    simpa only [prefixReward, weight, RenewalMarkedSum.started, ite_mul, one_mul, zero_mul] using hsum
  have h := integral_mono_ae (integrable_const T) hR hb
  simpa only [integral_const, probReal_univ, one_smul, hW] using h

/-- Expected inclusive cycle-start count divided by the real horizon tends to
one over the genuine positive mean length. Zero-length cycles are allowed. -/
theorem expected_count_div_tendsto (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    Tendsto (fun T : ℝ => (∫ ω, (count L T ω : ℝ) ∂μ) / T) atTop
      (𝓝 (1 / (∫ ω, L 0 ω ∂μ))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply ha.trans_le
    apply (div_le_div_iff₀ hm hT).mpr
    simpa only [one_mul, mul_one, mul_comm] using count_lower_bound hL hind hid hi hnon hT.le hm
  · intro b hb
    have hmconv := truncated_mean_tendsto hi
    have hinv : Tendsto (fun n : ℕ => 1 / (∫ ω, truncated L n 0 ω ∂μ)) atTop
        (𝓝 (1 / (∫ ω, L 0 ω ∂μ))) := tendsto_const_nhds.div hmconv hm.ne'
    obtain ⟨M, hMp, hMb⟩ := ((hmconv.eventually (eventually_gt_nhds hm)).and
      (hinv.eventually (eventually_lt_nhds hb))).exists
    have hupper : Tendsto (fun T : ℝ =>
        (1 + (M : ℝ) / T) / (∫ ω, truncated L M 0 ω ∂μ)) atTop
        (𝓝 (1 / (∫ ω, truncated L M 0 ω ∂μ))) := by
      have hdiv : Tendsto (fun T : ℝ => (M : ℝ) / T) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using
          (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
            Tendsto (fun T : ℝ => (M : ℝ) * T⁻¹) atTop (𝓝 ((M : ℝ) * 0)))
      simpa only [add_zero] using (tendsto_const_nhds.add hdiv).div_const
        (∫ ω, truncated L M 0 ω ∂μ)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hupper.eventually (eventually_lt_nhds hMb)] with T hT hTb
    apply lt_of_le_of_lt _ hTb
    have h := div_le_div_of_nonneg_right
      (count_upper_bound hL hind hid hi hnon (Nat.cast_nonneg M) hT.le hMp) hT.le
    convert h using 1
    field_simp

end IndependentStarts

/-- Primitive iid specialization; independence of a start and its current
length is derived from the preceding finite sum. -/
theorem iid_expected_count_div_tendsto [IsProbabilityMeasure μ] {L : ℕ → Ω → ℝ}
    (hL : ∀ n, Measurable (L n)) (hind : iIndepFun L μ)
    (hid : ∀ n, IdentDistrib (L n) (L 0) μ μ)
    (hi : Integrable (L 0) μ) (hnon : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
    (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    (∀ T : ℝ, 0 ≤ T → (∀ᵐ ω ∂μ, (indices L T ω).Finite) ∧
      Integrable (fun ω => (count L T ω : ℝ)) μ) ∧
    Tendsto (fun T : ℝ => (∫ ω, (count L T ω : ℝ) ∂μ) / T) atTop
      (𝓝 (1 / (∫ ω, L 0 ω ∂μ))) := by
  have hs n : IndepFun (start L n) (L n) μ := by
    convert hind.indepFun_sum_range_succ hL n using 1
    funext ω
    simp only [start, Finset.sum_apply]
  exact ⟨fun _ hT => count_finite_integrable hL hs hid hi hnon hT hm,
    expected_count_div_tendsto hL hs hid hi hnon hm⟩

end ItoPort.RenewalCountLimit
