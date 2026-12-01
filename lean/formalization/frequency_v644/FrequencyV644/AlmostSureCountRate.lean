import ItoPort.RegenerativeOccupationBound
import Mathlib.Probability.StrongLaw

/-! # Almost-sure switching rates at continuous horizons

The strong law identifies the asymptotic spacing of actual return times,
including a finite entry delay. The pathwise interpolation then sandwiches
a monotone count between its values at successive returns.
-/

noncomputable section
namespace ItoPort.AlmostSureCountRate
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology BigOperators

/-- The finite entry delay drops out of the strong law for successive return times. -/
theorem ae_tendsto_return_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {L : ℕ → Ω → ℝ} {R : ℕ → Ω → ℝ≥0}
    (hint : Integrable (L 0) μ) (hindep : Pairwise (fun i j => IndepFun (L i) (L j) μ))
    (hid : ∀ i, IdentDistrib (L i) (L 0) μ μ)
    (hinc : ∀ᵐ ω ∂μ, ∀ n, L n ω = (R (n + 1) ω : ℝ) - R n ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (R n ω : ℝ) / n) atTop (𝓝 (∫ ω, L 0 ω ∂μ)) := by
  filter_upwards [strong_law_ae_real L hint hindep hid, hinc] with ω hl hi
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, L i ω) = (R n ω : ℝ) - R 0 ω := by
    simp_rw [hi]
    exact Finset.sum_range_sub (fun i => (R i ω : ℝ)) n
  simp_rw [hsum] at hl
  have h := hl.add (tendsto_const_div_atTop_nhds_zero_nat (R 0 ω : ℝ))
  simpa only [sub_div, sub_add_cancel, add_zero] using h

/-- Shifting the numerator's index by one preserves its limiting average. -/
private theorem tendsto_succ_div {f : ℕ → ℝ} {v : ℝ}
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => f (n + 1) / n) atTop (𝓝 v) := by
  have hlinear : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    simpa [add_comm] using
      (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 0 1 (d := 1) one_ne_zero)
  have hs := (h.comp (tendsto_add_atTop_nat 1)).mul hlinear
  rw [mul_one] at hs
  apply hs.congr
  intro n
  dsimp only [Function.comp_apply]
  rw [Nat.cast_add_one]
  exact div_mul_div_cancel₀ (by positivity)

/-- Cancelling a common index in two convergent averages gives their ratio. -/
private theorem tendsto_ratio {f g : ℕ → ℝ} {v w : ℝ}
    (hf : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 v))
    (hg : Tendsto (fun n : ℕ => g n / n) atTop (𝓝 w)) (hw : w ≠ 0) :
    Tendsto (fun n : ℕ => f n / g n) atTop (𝓝 (v / w)) := by
  apply (hf.div hg hw).congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0) _ _

/-- A monotone count with affine values at returns has a rate at every
continuous horizon. The intercept allows arbitrary initial interventions. -/
theorem tendsto_count_div {R : ℕ → ℝ≥0} {N : ℝ≥0 → ℕ} {J q b : ℝ}
    (hJ : 0 < J) (havg : Tendsto (fun n : ℕ => (R n : ℝ) / n) atTop (𝓝 J))
    (hN : Monotone N) (hcount : ∀ n : ℕ, (N (R n) : ℝ) = q * n + b) :
    Tendsto (fun T : ℝ≥0 => (N T : ℝ) / T) atTop (𝓝 (q / J)) := by
  have hnum : Tendsto (fun n : ℕ => (N (R n) : ℝ) / n) atTop (𝓝 q) := by
    simpa [hcount, add_comm] using
      (tendsto_add_mul_div_add_mul_atTop_nhds b 0 q (d := 1) one_ne_zero)
  have hlo := tendsto_ratio hnum (tendsto_succ_div havg) hJ.ne'
  have hhi := tendsto_ratio (tendsto_succ_div hnum) havg hJ.ne'
  have hR : Tendsto (fun n => (R n : ℝ)) atTop atTop := by
    apply (havg.pos_mul_atTop hJ tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
  have cover {p : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) :
      ∀ᶠ T : ℝ≥0 in atTop, ∃ n, p n ∧ R n ≤ T ∧ T < R (n + 1) := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp hp
    filter_upwards [eventually_ge_atTop (R K)] with T hT
    have hex : ∃ n : ℕ, T < R (n + K) := by
      have he := (hR.comp (tendsto_add_atTop_nat K)).eventually (eventually_gt_atTop (T : ℝ))
      exact he.exists
    obtain ⟨n, hn, hsucc⟩ := RegenerativeOccupationBound.exists_current
      (R := fun j => R (j + K)) (by simpa using hT) hex
    exact ⟨n + K, hK _ (Nat.le_add_left _ _), hn, by simpa [Nat.add_right_comm] using hsucc⟩
  have hp := hR.eventually (eventually_gt_atTop (0 : ℝ))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [cover ((hlo.eventually (lt_mem_nhds ha)).and hp)] with T h
    obtain ⟨n, ⟨hl, hpos⟩, hn, hn'⟩ := h
    have hT : 0 < (T : ℝ) := hpos.trans_le hn
    apply hl.trans_le
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hT hn'.le).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hN hn)) hT.le)
  · intro a ha
    filter_upwards [cover ((hhi.eventually (gt_mem_nhds ha)).and hp)] with T h
    obtain ⟨n, ⟨hu, hpos⟩, hn, hn'⟩ := h
    apply lt_of_le_of_lt _ hu
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hN hn'.le)) T.2).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hn)

/-- Express a nonnegative-horizon rate with the real horizon used by
the finite-gain and expected-count statements. -/
theorem tendsto_toNNReal_div {f : ℝ≥0 → ℝ} {a : ℝ}
    (h : Tendsto (fun T : ℝ≥0 => f T / T) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ => f t.toNNReal / t) atTop (𝓝 a) := by
  apply (h.comp Real.tendsto_toNNReal_atTop).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, Real.coe_toNNReal t ht]

end ItoPort.AlmostSureCountRate
