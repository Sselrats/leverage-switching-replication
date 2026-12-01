import ItoPort.RenewalCountLimit

/-!+# Expected renewal counts after an integrable entry delay

The count consists of actual starts `D + sum_{k<n} L_k ≤ T`. Current-cycle
independence from each start is the probabilistic input; no count moment or
renewal conclusion is assumed. The delay need not have the cycle-length law.
-/

noncomputable section
namespace ItoPort.RenewalDelayedCount
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators

variable {Ω : Type*}

def start (D : Ω → ℝ) (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  D ω + RenewalCount.start L n ω

def indices (D : Ω → ℝ) (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : Set ℕ :=
  {n | start D L n ω ≤ T}

def count (D : Ω → ℝ) (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℕ :=
  (indices D L T ω).ncard

theorem start_le_iff (D : Ω → ℝ) (L : ℕ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) :
    start D L n ω ≤ T ↔ RenewalCount.start L n ω ≤ T - D ω := by
  dsimp [start]
  constructor <;> intro h <;> linarith

theorem indices_eq (D : Ω → ℝ) (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    indices D L T ω = RenewalCount.indices L (T - D ω) ω := by
  ext n
  exact start_le_iff D L T n ω

theorem count_hasSum {D : Ω → ℝ} {L : ℕ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (hf : (indices D L T ω).Finite) :
    HasSum (fun n => RenewalMarkedSum.startWeight (start D L n) T ω)
      (count D L T ω : ℝ) := by
  rw [indices_eq] at hf
  have h := RenewalCount.count_hasSum hf
  simpa only [count, indices_eq, RenewalCount.count, RenewalCount.weight,
    RenewalMarkedSum.startWeight, ← start_le_iff] using h

theorem prefixCount_eq (D : Ω → ℝ) (L : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) :
    RenewalMarkedSum.prefixCount (start D L) T m ω =
      RenewalCount.prefixCount L (T - D ω) m ω := by
  simp only [RenewalMarkedSum.prefixCount, RenewalMarkedSum.startWeight,
    RenewalCount.prefixCount, RenewalCount.weight, ← start_le_iff]

theorem prefixReward_eq (D : Ω → ℝ) (L Z : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) :
    RenewalMarkedSum.prefixReward (start D L) Z T m ω =
      RenewalCount.prefixReward L Z (T - D ω) m ω := by
  simp only [RenewalMarkedSum.prefixReward, RenewalMarkedSum.started,
    RenewalCount.prefixReward, RenewalCount.weight, ← start_le_iff,
    ite_mul, one_mul, zero_mul]

theorem prefixReward_le {D : Ω → ℝ} {L Z : ℕ → Ω → ℝ} {T M : ℝ} {ω : Ω}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hD : 0 ≤ D ω) (hL : ∀ n, 0 ≤ L n ω)
    (hZL : ∀ n, Z n ω ≤ L n ω) (hZM : ∀ n, Z n ω ≤ M) (m : ℕ) :
    RenewalMarkedSum.prefixReward (start D L) Z T m ω ≤ T + M := by
  rw [prefixReward_eq]
  by_cases h : 0 ≤ T - D ω
  · exact (RenewalCount.prefixReward_le_horizon_add h hM hL hZL hZM m).trans
      (by linarith)
  · have hzero : RenewalCount.prefixReward L Z (T - D ω) m ω = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      have hn : 0 ≤ RenewalCount.start L n ω := Finset.sum_nonneg fun k _ => hL k
      simp only [RenewalCount.weight, ite_eq_right (show ¬RenewalCount.start L n ω ≤ T - D ω by linarith), zero_mul]
    rw [hzero]
    positivity

section Measure
variable [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → ℝ} {L : ℕ → Ω → ℝ}
    (hD : Measurable D) (hL : ∀ n, Measurable (L n))
include hD hL

theorem measurable_start (n : ℕ) : Measurable (start D L n) :=
  hD.add (RenewalCount.measurable_start hL n)

theorem measurable_count (T : ℝ) : Measurable (count D L T) := by
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro n
  apply measurableSet_setOfPred.mp
  exact measurableSet_le (measurable_start hD hL n) measurable_const

/-- Uniform finite-prefix expectation bounds force finiteness of the actual
delayed-start set before the natural-cardinality representative is used. -/
theorem count_finite_of_prefix_bound [IsFiniteMeasure μ] (T : ℝ) {C : ℝ}
    (hb : ∀ m : ℕ, (∫ ω, RenewalMarkedSum.prefixCount (start D L) T m ω ∂μ) ≤ C) :
    (∀ᵐ ω ∂μ, (indices D L T ω).Finite) ∧
      Integrable (fun ω => (count D L T ω : ℝ)) μ ∧
      (∫ ω, (count D L T ω : ℝ) ∂μ) ≤ C := by
  let e : Ω → ℝ≥0∞ := fun ω => RenewalCount.extendedCount L (T - D ω) ω
  have hw n := RenewalMarkedSum.startWeight_measurable (measurable_start hD hL n) T
  have heq : ∀ ω, e ω = ∑' n, ENNReal.ofReal
      (RenewalMarkedSum.startWeight (start D L n) T ω) := by
    intro ω
    simp only [e, RenewalCount.extendedCount, RenewalCount.weight,
      RenewalMarkedSum.startWeight, ← start_le_iff]
  have he : Measurable e := by
    simp_rw [show e = fun ω => ∑' n, ENNReal.ofReal
      (RenewalMarkedSum.startWeight (start D L n) T ω) from funext heq]
    exact Measurable.tsum fun n => (hw n).ennreal_ofReal
  have hp m : Integrable (RenewalMarkedSum.prefixCount (start D L) T m) μ :=
    integrable_finsetSum _ fun n _ =>
      RenewalMarkedSum.startWeight_integrable (measurable_start hD hL n) T
  have hpnon m ω : 0 ≤ RenewalMarkedSum.prefixCount (start D L) T m ω := by
    rw [prefixCount_eq]
    exact RenewalCount.prefixCount_nonneg _ _ _ _
  have hB : (∫⁻ ω, e ω ∂μ) ≤ ENNReal.ofReal C := by
    have hei ω : e ω = ⨆ m : ℕ, ENNReal.ofReal
        (RenewalMarkedSum.prefixCount (start D L) T m ω) := by
      simp only [e, RenewalCount.extendedCount_eq_iSup, prefixCount_eq]
    simp_rw [hei]
    have hpm : ∀ m : ℕ, Measurable (fun ω => ENNReal.ofReal
        (RenewalMarkedSum.prefixCount (start D L) T m ω)) := fun m =>
      (Finset.measurable_sum _ fun n _ => hw n).ennreal_ofReal
    rw [lintegral_iSup hpm ?_]
    · apply iSup_le
      intro m
      rw [← ofReal_integral_eq_lintegral_ofReal (hp m) (ae_of_all _ (hpnon m))]
      exact ENNReal.ofReal_le_ofReal (hb m)
    · intro m n hmn ω
      apply ENNReal.ofReal_le_ofReal
      simp only [prefixCount_eq]
      exact RenewalCount.prefixCount_monotone _ _ _ hmn
  have hne := (hB.trans_lt ENNReal.ofReal_lt_top).ne
  have hf : ∀ᵐ ω ∂μ, (indices D L T ω).Finite := by
    filter_upwards [ae_lt_top he hne] with ω hω
    rw [indices_eq]
    exact (RenewalCount.finite_indices_iff _ _ _).mpr hω.ne
  have hecount : ∀ᵐ ω ∂μ, e ω = (count D L T ω : ℝ≥0∞) := by
    filter_upwards [hf] with ω hω
    rw [indices_eq] at hω
    simpa only [e, count, indices_eq, RenewalCount.count] using
      RenewalCount.extendedCount_eq_natCast hω
  have hi : Integrable (fun ω => (count D L T ω : ℝ)) μ :=
    (integrable_toReal_of_lintegral_ne_top he.aemeasurable hne).congr
      (hecount.mono fun ω hω => by simp only [hω, ENNReal.toReal_natCast])
  have hc : Tendsto (fun m : ℕ => ∫ ω,
      RenewalMarkedSum.prefixCount (start D L) T m ω ∂μ) atTop
      (𝓝 (∫ ω, (count D L T ω : ℝ) ∂μ)) := by
    apply integral_tendsto_of_tendsto_of_monotone hp hi
    · exact ae_of_all _ fun ω m n hmn => by
        simp only [prefixCount_eq]
        exact RenewalCount.prefixCount_monotone _ _ _ hmn
    · filter_upwards [hf] with ω hω
      simpa only [RenewalMarkedSum.prefixCount] using
        (count_hasSum hω).tendsto_sum_nat
  exact ⟨hf, hi, le_of_tendsto hc (Eventually.of_forall hb)⟩

end Measure

section IndependentStarts
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → ℝ} {L : ℕ → Ω → ℝ}
    (hD : Measurable D) (hL : ∀ n, Measurable (L n))
    (hind : ∀ n, IndepFun (start D L n) (L n) μ)
    (hid : ∀ n, IdentDistrib (L n) (L 0) μ μ)
    (hi : Integrable (L 0) μ)
    (hDn : ∀ᵐ ω ∂μ, 0 ≤ D ω) (hnon : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
include hD hL hind hid hi hDn hnon

open RenewalCountLimit in
 theorem prefix_count_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hmean : 0 < ∫ ω, truncated L M 0 ω ∂μ) (m : ℕ) :
    (∫ ω, RenewalMarkedSum.prefixCount (start D L) T m ω ∂μ) ≤
      (T + M) / (∫ ω, truncated L M 0 ω ∂μ) := by
  have hZ n : Integrable (truncated L M n) μ :=
    ((hid n).comp (measurable_id.min measurable_const)).integrable_iff.mpr
      (truncated_integrable hM hi)
  have hW := RenewalMarkedSum.iid_integral_prefixReward (measurable_start hD hL)
    (truncated_integrable hM hi)
    (fun n => (hind n).comp measurable_id (measurable_id.min measurable_const))
    (fun n => (hid n).comp (measurable_id.min measurable_const)) T m
  apply (le_div_iff₀ hmean).mpr
  rw [mul_comm, ← hW]
  have hR := RenewalMarkedSum.prefixReward_integrable (measurable_start hD hL) hZ T m
  have hb : ∀ᵐ ω ∂μ, RenewalMarkedSum.prefixReward (start D L) (truncated L M) T m ω ≤
      T + M := by
    filter_upwards [hDn, ae_all_iff.mpr hnon] with ω hd hl
    exact prefixReward_le hT hM hd hl (fun _ => min_le_left _ _) (fun _ => min_le_right _ _) m
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae hR (integrable_const (T + M)) hb

theorem count_finite_integrable {T : ℝ} (hT : 0 ≤ T)
    (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    (∀ᵐ ω ∂μ, (indices D L T ω).Finite) ∧
      Integrable (fun ω => (count D L T ω : ℝ)) μ := by
  obtain ⟨M, hM⟩ := RenewalCountLimit.exists_positive_truncated_mean hi hm
  have h := count_finite_of_prefix_bound hD hL T
    (prefix_count_bound hD hL hind hid hi hDn hnon (Nat.cast_nonneg M) hT hM)
  exact ⟨h.1, h.2.1⟩

open RenewalCountLimit in
 theorem count_upper_bound {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hmean : 0 < ∫ ω, truncated L M 0 ω ∂μ) :
    (∫ ω, (count D L T ω : ℝ) ∂μ) ≤ (T + M) / (∫ ω, truncated L M 0 ω ∂μ) :=
  (count_finite_of_prefix_bound hD hL T
    (prefix_count_bound hD hL hind hid hi hDn hnon hM hT hmean)).2.2

/-- The integrable entry delay contributes only its fixed expectation to the
lower bound. No independence between the delay and a completed count is used. -/
theorem count_lower_bound (hDi : Integrable D μ) {T : ℝ} (hT : 0 ≤ T)
    (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    T - (∫ ω, D ω ∂μ) ≤ (∫ ω, L 0 ω ∂μ) * ∫ ω, (count D L T ω : ℝ) ∂μ := by
  obtain ⟨hf, hN⟩ := count_finite_integrable hD hL hind hid hi hDn hnon hT hm
  have hc := hf.mono fun ω hω => count_hasSum hω
  obtain ⟨hR, hW⟩ := RenewalMarkedSum.iid_integral_started_sum
    (measurable_start hD hL) hi hind hid T hN hc
  have hs := RenewalMarkedSum.iid_summable_started_sum
    (measurable_start hD hL) hi hind hid T hN hc
  have hb : ∀ᵐ ω ∂μ, T - D ω ≤
      ∑' n, RenewalMarkedSum.started (start D L n) (L n) T ω := by
    filter_upwards [hf, hs, ae_all_iff.mpr hnon] with ω hω hsω hnω
    rw [indices_eq] at hω
    obtain ⟨m, hm⟩ := RenewalCount.exists_prefix_length_gt hω
    apply hm.le.trans
    rw [← prefixReward_eq]
    exact hsω.sum_le_tsum (Finset.range m) (fun n _ => by
      simp only [RenewalMarkedSum.started]
      split_ifs
      · exact hnω n
      · exact le_rfl)
  have h := integral_mono_ae ((integrable_const T).sub hDi) hR hb
  change (∫ ω, T - D ω ∂μ) ≤ _ at h
  simpa only [integral_sub (integrable_const T) hDi, integral_const, probReal_univ,
    one_smul, hW] using h

/-- Elementary renewal theorem after a nonnegative integrable entry delay.
Current-cycle independence is enough; iid families provide it from finite
prefix independence. Starts at the terminal time are included. -/
theorem expected_count_div_tendsto (hDi : Integrable D μ)
    (hm : 0 < ∫ ω, L 0 ω ∂μ) :
    Tendsto (fun T : ℝ => (∫ ω, (count D L T ω : ℝ) ∂μ) / T) atTop
      (𝓝 (1 / (∫ ω, L 0 ω ∂μ))) := by
  have const_div_zero (c : ℝ) : Tendsto (fun T : ℝ => c / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
        Tendsto (fun T : ℝ => c * T⁻¹) atTop (𝓝 (c * 0)))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlow : Tendsto (fun T : ℝ => (1 - (∫ ω, D ω ∂μ) / T) /
        (∫ ω, L 0 ω ∂μ)) atTop (𝓝 (1 / (∫ ω, L 0 ω ∂μ))) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub (const_div_zero (∫ ω, D ω ∂μ))).div_const
          (∫ ω, L 0 ω ∂μ)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlow.eventually (eventually_gt_nhds ha)] with T hT haT
    apply haT.trans_le
    apply (div_le_div_iff₀ hm hT).mpr
    have hb := count_lower_bound hD hL hind hid hi hDn hnon hDi hT.le hm
    have he : (1 - (∫ ω, D ω ∂μ) / T) * T = T - (∫ ω, D ω ∂μ) := by
      field_simp
    simpa only [he, mul_comm] using hb
  · intro b hb
    have hmconv := RenewalCountLimit.truncated_mean_tendsto hi
    have hinv : Tendsto (fun n : ℕ => 1 / (∫ ω, RenewalCountLimit.truncated L n 0 ω ∂μ))
        atTop (𝓝 (1 / (∫ ω, L 0 ω ∂μ))) := tendsto_const_nhds.div hmconv hm.ne' 
    obtain ⟨M, hMp, hMb⟩ := ((hmconv.eventually (eventually_gt_nhds hm)).and
      (hinv.eventually (eventually_lt_nhds hb))).exists
    have hupper : Tendsto (fun T : ℝ =>
        (1 + (M : ℝ) / T) / (∫ ω, RenewalCountLimit.truncated L M 0 ω ∂μ)) atTop
        (𝓝 (1 / (∫ ω, RenewalCountLimit.truncated L M 0 ω ∂μ))) := by
      simpa only [add_zero] using (tendsto_const_nhds.add (const_div_zero M)).div_const
        (∫ ω, RenewalCountLimit.truncated L M 0 ω ∂μ)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hupper.eventually (eventually_lt_nhds hMb)] with T hT hTb
    apply lt_of_le_of_lt _ hTb
    have h := div_le_div_of_nonneg_right
      (count_upper_bound hD hL hind hid hi hDn hnon (Nat.cast_nonneg M) hT.le hMp) hT.le
    convert h using 1
    field_simp

end IndependentStarts

end ItoPort.RenewalDelayedCount
