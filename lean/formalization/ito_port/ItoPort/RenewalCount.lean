import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Actual renewal-start counts and finite truncations

Cycle n starts at the sum of lengths with indices strictly below n. The
closed-horizon count includes the initial start at zero and allows zero cycle
lengths. Its exceptional infinite-set representative is never interpreted as
an actual finite count before almost-sure finiteness has been proved.
-/

noncomputable section
namespace ItoPort.RenewalCount
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators

variable {Ω : Type*}

def start (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range n, L k ω

def indices (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : Set ℕ := {n | start L n ω ≤ T}

def count (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℕ := (indices L T ω).ncard

def weight (L : ℕ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if start L n ω ≤ T then 1 else 0

def prefixCount (L : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range m, weight L T n ω

def extendedCount (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (weight L T n ω)

def prefixReward (L Z : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range m, weight L T n ω * Z n ω

@[simp] theorem start_zero (L : ℕ → Ω → ℝ) (ω : Ω) : start L 0 ω = 0 := by simp [start]

theorem start_succ (L : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    start L (n + 1) ω = start L n ω + L n ω := by simp [start, Finset.sum_range_succ]

theorem start_monotone {L : ℕ → Ω → ℝ} {ω : Ω} (hL : ∀ n, 0 ≤ L n ω) :
    Monotone (fun n => start L n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [start_succ]
  exact le_add_of_nonneg_right (hL n)

theorem weight_nonneg (L : ℕ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ weight L T n ω := by
  classical
  by_cases h : start L n ω ≤ T <;> simp [weight, h]

theorem weight_le_one (L : ℕ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) :
    weight L T n ω ≤ 1 := by
  classical
  by_cases h : start L n ω ≤ T <;> simp [weight, h]

theorem prefixCount_nonneg (L : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) :
    0 ≤ prefixCount L T m ω := Finset.sum_nonneg fun n _ => weight_nonneg L T n ω

theorem prefixCount_le (L : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) :
    prefixCount L T m ω ≤ m := by
  simpa only [prefixCount, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.range m) (fun n _ => weight_le_one L T n ω)

theorem prefixCount_monotone (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    Monotone (fun m => prefixCount L T m ω) := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [prefixCount, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (weight_nonneg L T m ω)

theorem ofReal_prefixCount (L : ℕ → Ω → ℝ) (T : ℝ) (m : ℕ) (ω : Ω) :
    ENNReal.ofReal (prefixCount L T m ω) =
      ∑ n ∈ Finset.range m, ENNReal.ofReal (weight L T n ω) := by
  exact ENNReal.ofReal_sum_of_nonneg fun n _ => weight_nonneg L T n ω

theorem extendedCount_eq_iSup (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    extendedCount L T ω = ⨆ m : ℕ, ENNReal.ofReal (prefixCount L T m ω) := by
  simp only [extendedCount, ENNReal.tsum_eq_iSup_nat, ofReal_prefixCount]

theorem extendedCount_eq_encard (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    extendedCount L T ω = ((indices L T ω).encard : ℝ≥0∞) := by
  classical
  have he : (fun n => ENNReal.ofReal (weight L T n ω)) =
      (indices L T ω).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext n
    by_cases h : start L n ω ≤ T <;> simp [weight, indices, h]
  rw [extendedCount, he, ← tsum_subtype]
  exact ENNReal.tsum_set_one (indices L T ω)

theorem finite_indices_iff (L : ℕ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    (indices L T ω).Finite ↔ extendedCount L T ω ≠ ⊤ := by
  rw [extendedCount_eq_encard, ne_eq, ENat.toENNReal_eq_top, ← ne_eq, Set.encard_ne_top_iff]

theorem extendedCount_eq_natCast {L : ℕ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (hf : (indices L T ω).Finite) : extendedCount L T ω = (count L T ω : ℝ≥0∞) := by
  rw [extendedCount_eq_encard, ← hf.cast_ncard_eq]
  simp [count]

theorem prefixCount_tendsto {L : ℕ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (hf : (indices L T ω).Finite) :
    Tendsto (fun m => prefixCount L T m ω) atTop (𝓝 (count L T ω : ℝ)) := by
  have h := (ENNReal.tendsto_toReal ((finite_indices_iff L T ω).mp hf)).comp
    (ENNReal.tendsto_nat_tsum (fun n => ENNReal.ofReal (weight L T n ω)))
  simp only [← ofReal_prefixCount, ENNReal.toReal_ofReal (prefixCount_nonneg L T _ ω),
    Function.comp_def] at h
  change Tendsto (fun m => prefixCount L T m ω) atTop
    (𝓝 ((extendedCount L T ω).toReal)) at h
  simpa only [extendedCount_eq_natCast hf, ENNReal.toReal_natCast] using h

theorem count_hasSum {L : ℕ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (hf : (indices L T ω).Finite) :
    HasSum (fun n => weight L T n ω) (count L T ω : ℝ) :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun n => weight_nonneg L T n ω) _).mpr
    (prefixCount_tendsto hf)

theorem count_eq_tsum {L : ℕ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (hf : (indices L T ω).Finite) :
    (count L T ω : ℝ) = ∑' n, weight L T n ω := (count_hasSum hf).tsum_eq.symm

/-- The cumulative truncated length of started cycles overshoots a horizon by
at most one bounded increment. This is a pathwise fact, not Wald's identity. -/
theorem prefixReward_le_horizon_add {L Z : ℕ → Ω → ℝ} {T M : ℝ} {ω : Ω}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hL : ∀ n, 0 ≤ L n ω)
    (hZL : ∀ n, Z n ω ≤ L n ω) (hZM : ∀ n, Z n ω ≤ M) (m : ℕ) :
    prefixReward L Z T m ω ≤ T + M := by
  classical
  induction m with
  | zero => simp only [prefixReward, Finset.range_zero, Finset.sum_empty]; positivity
  | succ m ih =>
    simp only [prefixReward, Finset.sum_range_succ] at ih ⊢
    by_cases hm : start L m ω ≤ T
    · have hsum : (∑ n ∈ Finset.range m, weight L T n ω * Z n ω) ≤ start L m ω := by
        apply Finset.sum_le_sum
        intro n hn
        by_cases h : start L n ω ≤ T
        · simpa only [weight, ite_eq_left h, one_mul] using hZL n
        · simpa only [weight, ite_eq_right h, zero_mul] using hL n
      rw [show weight L T m ω = 1 by simp [weight, hm], one_mul]
      exact (add_le_add hsum (hZM m)).trans (add_le_add hm le_rfl)
    · simpa only [weight, ite_eq_right hm, zero_mul, add_zero] using ih

/-- A finite start set has a first cycle start strictly beyond the horizon.
The lengths of the cycles started before it already exceed the horizon. -/
theorem exists_prefix_length_gt {L : ℕ → Ω → ℝ} {T : ℝ} {ω : Ω}
    (hf : (indices L T ω).Finite) : ∃ m : ℕ, T < prefixReward L L T m ω := by
  classical
  obtain ⟨N, hN⟩ := hf.bddAbove
  have hex : ∃ n : ℕ, T < start L n ω := by
    refine ⟨N + 1, lt_of_not_ge ?_⟩
    intro hn
    have hn' := hN (show N + 1 ∈ indices L T ω from hn)
    omega
  let m := Nat.find hex
  have hm : T < start L m ω := Nat.find_spec hex
  have he : prefixReward L L T m ω = start L m ω := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnm : n < m := Finset.mem_range.mp hn
    have hs : start L n ω ≤ T := le_of_not_gt (Nat.find_min hex hnm)
    simp [weight, hs]
  exact ⟨m, he.symm ▸ hm⟩


section Measure
variable [MeasurableSpace Ω] {μ : Measure Ω}
  {L : ℕ → Ω → ℝ} (hL : ∀ n, Measurable (L n))
include hL

theorem measurable_start (n : ℕ) : Measurable (start L n) :=
  Finset.measurable_sum _ fun k _ => hL k

theorem measurable_weight (T : ℝ) (n : ℕ) : Measurable (weight L T n) :=
  measurable_const.indicator (measurableSet_le (measurable_start hL n) measurable_const)

theorem measurable_count (T : ℝ) : Measurable (count L T) := by
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro n
  apply measurableSet_setOfPred.mp
  exact measurableSet_le (measurable_start hL n) measurable_const

theorem measurable_extendedCount (T : ℝ) : Measurable (extendedCount L T) :=
  Measurable.tsum fun n => (measurable_weight hL T n).ennreal_ofReal

theorem integrable_weight [IsFiniteMeasure μ] (T : ℝ) (n : ℕ) :
    Integrable (weight L T n) μ :=
  (integrable_const 1).indicator (measurableSet_le (measurable_start hL n) measurable_const)

theorem integrable_prefixCount [IsFiniteMeasure μ] (T : ℝ) (m : ℕ) :
    Integrable (prefixCount L T m) μ :=
  integrable_finsetSum _ fun n _ => integrable_weight hL T n

theorem integral_prefixCount [IsFiniteMeasure μ] (T : ℝ) (m : ℕ) :
    (∫ ω, prefixCount L T m ω ∂μ) = ∑ n ∈ Finset.range m, ∫ ω, weight L T n ω ∂μ :=
  integral_finsetSum _ fun n _ => integrable_weight hL T n

/-- A bounded sequence of genuine prefix expectations forces the actual
extended count finite before its natural-cardinality representative is used. -/
theorem count_finite_integrable_of_prefix_bound [IsFiniteMeasure μ] (T : ℝ) {C : ℝ}
    (hb : ∀ m : ℕ, (∫ ω, prefixCount L T m ω ∂μ) ≤ C) :
    (∀ᵐ ω ∂μ, (indices L T ω).Finite) ∧ Integrable (fun ω => (count L T ω : ℝ)) μ ∧
      (∫ ω, (count L T ω : ℝ) ∂μ) ≤ C ∧
      Tendsto (fun m : ℕ => ∫ ω, prefixCount L T m ω ∂μ)
        atTop (𝓝 (∫ ω, (count L T ω : ℝ) ∂μ)) := by
  have hB : (∫⁻ ω, extendedCount L T ω ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [extendedCount_eq_iSup]
    have hm : ∀ m : ℕ, Measurable (fun ω => ENNReal.ofReal (prefixCount L T m ω)) :=
      fun m => (Finset.measurable_sum (Finset.range m)
        (fun n _ => measurable_weight hL T n)).ennreal_ofReal
    rw [lintegral_iSup hm ?_]
    · apply iSup_le
      intro m
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_prefixCount hL T m)
        (ae_of_all _ (prefixCount_nonneg L T m))]
      exact ENNReal.ofReal_le_ofReal (hb m)
    · intro m n hmn ω
      exact ENNReal.ofReal_le_ofReal (prefixCount_monotone L T ω hmn)
  have hne := (hB.trans_lt ENNReal.ofReal_lt_top).ne
  have hf : ∀ᵐ ω ∂μ, (indices L T ω).Finite :=
    (ae_lt_top (measurable_extendedCount hL T) hne).mono fun ω hω =>
      (finite_indices_iff L T ω).mpr hω.ne
  have hi : Integrable (fun ω => (count L T ω : ℝ)) μ :=
    (integrable_toReal_of_lintegral_ne_top (measurable_extendedCount hL T).aemeasurable hne).congr
      (hf.mono fun ω hω => by simp only [extendedCount_eq_natCast hω, ENNReal.toReal_natCast])
  have hc : Tendsto (fun m : ℕ => ∫ ω, prefixCount L T m ω ∂μ)
      atTop (𝓝 (∫ ω, (count L T ω : ℝ) ∂μ)) := by
    apply integral_tendsto_of_tendsto_of_monotone (integrable_prefixCount hL T) hi
    · exact ae_of_all _ (prefixCount_monotone L T)
    · exact hf.mono fun _ hω => prefixCount_tendsto hω
  exact ⟨hf, hi, le_of_tendsto hc (Eventually.of_forall hb), hc⟩

end Measure
end ItoPort.RenewalCount
