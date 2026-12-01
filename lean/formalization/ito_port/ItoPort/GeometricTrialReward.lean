import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rewards accumulated on failed independent marked trials

The sums below count exactly those trials preceding the first success. A
trial's reward may be correlated with its own success flag; only different
marked trials are independent. All expectation identities are derived from
finite-product independence and Tonelli, including the possibility of an
infinite sum when the success probability is zero.
-/

noncomputable section
namespace ItoPort.GeometricTrialReward
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The indicator of a failed trial. -/
def failure (s : M → Bool) (z : M) : ℝ≥0∞ := if s z = false then 1 else 0

/-- The reward of one failed trial; successful-trial rewards are omitted. -/
def failedReward (s : M → Bool) (v : M → ℝ≥0∞) (z : M) : ℝ≥0∞ :=
  if s z = false then v z else 0

/-- One precisely when all trials strictly before `n` failed. -/
def survive (X : ℕ → Ω → M) (s : M → Bool) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, failure s (X i ω)

/-- Number of failures before the first success, as a nonnegative extended sum. -/
def failureCount (X : ℕ → Ω → M) (s : M → Bool) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, survive X s (n+1) ω

/-- Total failed-trial reward before the first success. -/
def totalReward (X : ℕ → Ω → M) (s : M → Bool) (v : M → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, survive X s n ω * failedReward s v (X n ω)

lemma failure_measurable {s : M → Bool} (hs : Measurable s) : Measurable (failure s) := by
  exact measurable_const.ite (hs (measurableSet_singleton false)) measurable_const

lemma failedReward_measurable {s : M → Bool} {v : M → ℝ≥0∞}
    (hs : Measurable s) (hv : Measurable v) : Measurable (failedReward s v) := by
  exact hv.ite (hs (measurableSet_singleton false)) measurable_const

lemma survive_measurable {X : ℕ → Ω → M} {s : M → Bool}
    (hX : ∀ i, Measurable (X i)) (hs : Measurable s) (n : ℕ) :
    Measurable (survive X s n) := by
  exact Finset.measurable_prod _ fun i _ => (failure_measurable hs).comp (hX i)

omit [MeasurableSpace Ω] [MeasurableSpace M] in
lemma survive_eq_indicator (X : ℕ → Ω → M) (s : M → Bool) (n : ℕ) (ω : Ω) :
    survive X s n ω = if ∀ i < n, s (X i ω) = false then 1 else 0 := by
  induction n with
  | zero => simp [survive]
  | succ n ih =>
    have he : (∀ i < n+1, s (X i ω) = false) ↔
        (∀ i < n, s (X i ω) = false) ∧ s (X n ω) = false := by
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega),h n (by omega)⟩
      · rintro ⟨h,hn⟩ i hi
        by_cases hin : i < n
        · exact h i hin
        · have : i=n := by omega
          simpa [this] using hn
    rw [survive,Finset.prod_range_succ]
    change survive X s n ω * failure s (X n ω) = _
    simp only [ih,he]
    by_cases h : ∀ i < n, s (X i ω) = false <;>
      by_cases hn : s (X n ω) = false <;> simp [failure,h,hn]

omit [MeasurableSpace Ω] [MeasurableSpace M] in
lemma totalReward_term_eq (X : ℕ → Ω → M) (s : M → Bool) (v : M → ℝ≥0∞)
    (n : ℕ) (ω : Ω) :
    survive X s n ω * failedReward s v (X n ω) =
      if ∀ i ≤ n, s (X i ω) = false then v (X n ω) else 0 := by
  have he : (∀ i ≤ n, s (X i ω) = false) ↔
      (∀ i < n, s (X i ω) = false) ∧ s (X n ω) = false := by
    constructor
    · intro h; exact ⟨fun i hi => h i hi.le,h n le_rfl⟩
    · rintro ⟨h,hn⟩ i hi
      rcases hi.eq_or_lt with rfl | hi
      · exact hn
      · exact h i hi
  simp only [survive_eq_indicator,he]
  by_cases h : ∀ i < n, s (X i ω) = false <;>
    by_cases hn : s (X n ω) = false <;> simp [failedReward,h,hn]

omit [MeasurableSpace Ω] [MeasurableSpace M] in
/-- Pointwise interpretation at a genuine first success, including success
on the very first trial (`N=0`). -/
lemma failureCount_eq_firstSuccess (X : ℕ → Ω → M) (s : M → Bool) (ω : Ω) (N : ℕ)
    (hfail : ∀ i < N, s (X i ω)=false) (hsuccess : s (X N ω)=true) :
    failureCount X s ω = N := by
  have ht (n : ℕ) : survive X s (n+1) ω = if n<N then 1 else 0 := by
    rw [survive_eq_indicator]
    by_cases hn : n<N
    · have hall : ∀ i < n+1, s (X i ω)=false := fun i hi => hfail i (by omega)
      simp only [ite_eq_left hn,ite_eq_left hall]
    · have hall : ¬∀ i<n+1, s (X i ω)=false := by
        intro h
        have hh := h N (by omega)
        simp [hsuccess] at hh
      simp only [ite_eq_right hn,ite_eq_right hall]
  unfold failureCount
  simp_rw [ht]
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by simp_all)]
  calc
    (∑ n ∈ Finset.range N, if n<N then (1:ℝ≥0∞) else 0) =
        ∑ _n ∈ Finset.range N, (1:ℝ≥0∞) :=
      Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.mp hi)]
    _ = N := by simp

omit [MeasurableSpace Ω] [MeasurableSpace M] in
lemma totalReward_eq_firstSuccess (X : ℕ → Ω → M) (s : M → Bool) (v : M → ℝ≥0∞)
    (ω : Ω) (N : ℕ) (hfail : ∀ i < N, s (X i ω)=false)
    (hsuccess : s (X N ω)=true) :
    totalReward X s v ω = ∑ i ∈ Finset.range N, v (X i ω) := by
  have ht (n : ℕ) : survive X s n ω * failedReward s v (X n ω) =
      if n<N then v (X n ω) else 0 := by
    rw [totalReward_term_eq]
    by_cases hn : n<N
    · have hall : ∀ i ≤ n, s (X i ω)=false := fun i hi => hfail i (by omega)
      simp only [ite_eq_left hn,ite_eq_left hall]
    · have hall : ¬∀ i≤n, s (X i ω)=false := by
        intro h
        have hh := h N (by omega)
        simp [hsuccess] at hh
      simp only [ite_eq_right hn,ite_eq_right hall]
  unfold totalReward
  simp_rw [ht]
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by simp_all)]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

lemma failureCount_measurable {X : ℕ → Ω → M} {s : M → Bool}
    (hX : ∀ i, Measurable (X i)) (hs : Measurable s) : Measurable (failureCount X s) :=
  Measurable.tsum fun n => survive_measurable hX hs (n+1)

lemma totalReward_measurable {X : ℕ → Ω → M} {s : M → Bool} {v : M → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (hs : Measurable s) (hv : Measurable v) :
    Measurable (totalReward X s v) :=
  Measurable.tsum fun n =>
    (survive_measurable hX hs n).mul ((failedReward_measurable hs hv).comp (hX n))

/-- Actual success probability under the common marked-trial law. -/
def successProbability (μ : Measure Ω) (X : ℕ → Ω → M) (s : M → Bool) : ℝ≥0∞ :=
  μ {ω | s (X 0 ω) = true}

omit [MeasurableSpace M] in
lemma successProbability_le_one (X : ℕ → Ω → M) (s : M → Bool) :
    successProbability μ X s ≤ 1 := prob_le_one

section IID
variable {X : ℕ → Ω → M} (hX : ∀ i, Measurable (X i))
  (hI : iIndepFun X μ) (hD : ∀ i, IdentDistrib (X i) (X 0) μ μ)
  {s : M → Bool} (hs : Measurable s)

include hX hI hD

omit [IsProbabilityMeasure μ] in
/-- Factorization uses the actual common law of the marked trials. -/
theorem lintegral_product (S : Finset ℕ) (v : ℕ → M → ℝ≥0∞)
    (hv : ∀ i, Measurable (v i)) :
    (∫⁻ ω, ∏ i ∈ S, v i (X i ω) ∂μ) = ∏ i ∈ S, ∫⁻ ω, v i (X 0 ω) ∂μ := by
  calc
    (∫⁻ ω, ∏ i ∈ S, v i (X i ω) ∂μ) = ∏ i ∈ S, ∫⁻ ω, v i (X i ω) ∂μ := by
      simpa only [Function.comp_apply] using
        lintegral_prod_eq_prod_lintegral_of_indepFun S _ (hI.comp v hv)
          (fun i => (hv i).comp (hX i))
    _ = _ := Finset.prod_congr rfl fun i _ => ((hD i).comp (hv i)).lintegral_eq

omit [IsProbabilityMeasure μ] in
include hs in
theorem lintegral_survive (n : ℕ) :
    (∫⁻ ω, survive X s n ω ∂μ) = (∫⁻ ω, failure s (X 0 ω) ∂μ)^n := by
  unfold survive
  rw [lintegral_product hX hI hD _ (fun _ => failure s)
    (fun _ => failure_measurable hs)]
  simp

include hs

omit [IsProbabilityMeasure μ] in
/-- Reward at trial `n` is independent of all earlier failure flags, while
its dependence on its own flag is retained in the one-trial expectation. -/
theorem lintegral_reward_term {v : M → ℝ≥0∞} (hv : Measurable v) (n : ℕ) :
    (∫⁻ ω, survive X s n ω * failedReward s v (X n ω) ∂μ) =
      (∫⁻ ω, failure s (X 0 ω) ∂μ)^n * ∫⁻ ω, failedReward s v (X 0 ω) ∂μ := by
  let w : ℕ → M → ℝ≥0∞ := fun i => if i=n then failedReward s v else failure s
  have hw : ∀ i, Measurable (w i) := by
    intro i
    by_cases hi : i=n <;> simp only [w,hi,ite_true,ite_false]
    · exact failedReward_measurable hs hv
    · exact failure_measurable hs
  have hp (ω : Ω) : (∏ i ∈ Finset.range (n+1), w i (X i ω)) =
      survive X s n ω * failedReward s v (X n ω) := by
    rw [Finset.prod_range_succ]
    simp only [w,ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp [ne_of_lt (Finset.mem_range.mp hi)]
  have he := lintegral_product hX hI hD (Finset.range (n+1)) w hw
  simp_rw [hp] at he
  rw [he,Finset.prod_range_succ]
  simp only [w,ite_true]
  congr 1
  calc
    (∏ i ∈ Finset.range n, ∫⁻ ω, (if i=n then failedReward s v else failure s) (X 0 ω) ∂μ) =
        ∏ _i ∈ Finset.range n, ∫⁻ ω, failure s (X 0 ω) ∂μ := by
          apply Finset.prod_congr rfl
          intro i hi
          simp [ne_of_lt (Finset.mem_range.mp hi)]
    _ = _ := by simp

omit [IsProbabilityMeasure μ] in
/-- Geometric failure-count expectation, without any assumed count law. -/
theorem lintegral_failureCount :
    (∫⁻ ω, failureCount X s ω ∂μ) =
      (∫⁻ ω, failure s (X 0 ω) ∂μ) / (1-(∫⁻ ω, failure s (X 0 ω) ∂μ)) := by
  unfold failureCount
  rw [lintegral_tsum (fun n => (survive_measurable hX hs (n+1)).aemeasurable)]
  simp_rw [lintegral_survive hX hI hD hs]
  exact ENNReal.tsum_geometric_add_one _

omit [IsProbabilityMeasure μ] in
/-- Tonelli turns the actual stopped reward into the geometric reward formula. -/
theorem lintegral_totalReward {v : M → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ ω, totalReward X s v ω ∂μ) =
      (∫⁻ ω, failedReward s v (X 0 ω) ∂μ) /
        (1-(∫⁻ ω, failure s (X 0 ω) ∂μ)) := by
  unfold totalReward
  rw [lintegral_tsum (f := fun n ω => survive X s n ω * failedReward s v (X n ω))
    (μ := μ) (fun n =>
      ((survive_measurable hX hs n).mul ((failedReward_measurable hs hv).comp (hX n))).aemeasurable)]
  simp_rw [lintegral_reward_term hX hI hD hs hv]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,div_eq_mul_inv,mul_comm]

omit hI hD in
/-- The failure probability is the complement of the actual success event. -/
theorem lintegral_failure_eq_one_sub :
    (∫⁻ ω, failure s (X 0 ω) ∂μ) = 1-successProbability μ X s := by
  have hfalse : MeasurableSet {ω | s (X 0 ω)=false} :=
    (hs.comp (hX 0)) (measurableSet_singleton false)
  have htrue : MeasurableSet {ω | s (X 0 ω)=true} :=
    (hs.comp (hX 0)) (measurableSet_singleton true)
  have he : {ω | s (X 0 ω)=false} = {ω | s (X 0 ω)=true}ᶜ := by
    ext ω
    cases h : s (X 0 ω) <;> simp [h]
  calc
    (∫⁻ ω, failure s (X 0 ω) ∂μ) =
        ∫⁻ ω, {ω | s (X 0 ω)=false}.indicator 1 ω ∂μ := by
      apply lintegral_congr
      intro ω
      simp [failure,Set.indicator]
    _ = _ := by rw [lintegral_indicator_one hfalse,he,prob_compl_eq_one_sub htrue]; rfl

/-- The literal geometric expectation `(1-p)/p`. -/
theorem expected_failureCount :
    (∫⁻ ω, failureCount X s ω ∂μ) =
      (1-successProbability μ X s) / successProbability μ X s := by
  rw [lintegral_failureCount hX hI hD hs,lintegral_failure_eq_one_sub hX hs,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (successProbability_le_one X s)]

/-- The literal geometric reward formula `E[V 1_failure]/p`. -/
theorem expected_totalReward {v : M → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ ω, totalReward X s v ω ∂μ) =
      (∫⁻ ω, failedReward s v (X 0 ω) ∂μ) / successProbability μ X s := by
  rw [lintegral_totalReward hX hI hD hs hv,lintegral_failure_eq_one_sub hX hs,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (successProbability_le_one X s)]

/-- Positive success probability and finite one-trial failed reward imply
actual integrability of the accumulated real reward, with the same formula. -/
theorem totalReward_integrable_and_integral {v : M → ℝ≥0∞} (hv : Measurable v)
    (hp : 0 < successProbability μ X s)
    (hV : (∫⁻ ω, failedReward s v (X 0 ω) ∂μ) ≠ ∞) :
    Integrable (fun ω => (totalReward X s v ω).toReal) μ ∧
      (∫ ω, (totalReward X s v ω).toReal ∂μ) =
        (∫ ω, (failedReward s v (X 0 ω)).toReal ∂μ) /
          (successProbability μ X s).toReal := by
  have hm : AEMeasurable (totalReward X s v) μ := (totalReward_measurable hX hs hv).aemeasurable
  have hfinite : (∫⁻ ω, totalReward X s v ω ∂μ) ≠ ∞ := by
    rw [expected_totalReward hX hI hD hs hv]
    exact ENNReal.div_ne_top hV hp.ne'
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hfinite,?_⟩
  have hfm : AEMeasurable (fun ω => failedReward s v (X 0 ω)) μ :=
    ((failedReward_measurable hs hv).comp (hX 0)).aemeasurable
  rw [integral_toReal hm (ae_lt_top' hm hfinite), expected_totalReward hX hI hD hs hv,
    ENNReal.toReal_div, integral_toReal hfm (ae_lt_top' hfm hV)]

/-- The failure count is genuinely integrable, rather than merely assigned
an expectation by totalizing a divergent real integral. -/
theorem failureCount_integrable_and_integral (hp : 0 < successProbability μ X s) :
    Integrable (fun ω => (failureCount X s ω).toReal) μ ∧
      (∫ ω, (failureCount X s ω).toReal ∂μ) =
        (1-(successProbability μ X s).toReal) / (successProbability μ X s).toReal := by
  have hm : AEMeasurable (failureCount X s) μ := (failureCount_measurable hX hs).aemeasurable
  have hfinite : (∫⁻ ω, failureCount X s ω ∂μ) ≠ ∞ := by
    rw [expected_failureCount hX hI hD hs]
    exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hp.ne'
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hfinite,?_⟩
  rw [integral_toReal hm (ae_lt_top' hm hfinite),expected_failureCount hX hI hD hs,
    ENNReal.toReal_div,ENNReal.toReal_sub_of_le (successProbability_le_one X s)
      ENNReal.one_ne_top]
  simp

/-- Adapter for ordinary nonnegative integrable rewards. Taking the mark
space to be `Bool × ℝ≥0` gives literal success/reward marked trials. -/
theorem nnrealReward_integrable_and_integral {v : M → ℝ≥0} (hv : Measurable v)
    (hV : Integrable (fun ω => (v (X 0 ω) : ℝ)) μ)
    (hp : 0 < successProbability μ X s) :
    Integrable (fun ω => (totalReward X s (fun z => (v z : ℝ≥0∞)) ω).toReal) μ ∧
      (∫ ω, (totalReward X s (fun z => (v z : ℝ≥0∞)) ω).toReal ∂μ) =
        (∫ ω, if s (X 0 ω)=false then (v (X 0 ω) : ℝ) else 0 ∂μ) /
          (successProbability μ X s).toReal := by
  have hset : MeasurableSet {ω | s (X 0 ω)=false} :=
    (hs.comp (hX 0)) (measurableSet_singleton false)
  have hr : Integrable (fun ω => if s (X 0 ω)=false then (v (X 0 ω) : ℝ) else 0) μ := by
    apply (hV.indicator hset).congr
    filter_upwards [] with ω
    by_cases hh : s (X 0 ω)=false <;> simp [Set.indicator,hh]
  have hn : 0 ≤ᵐ[μ] (fun ω => if s (X 0 ω)=false then (v (X 0 ω) : ℝ) else 0) := by
    filter_upwards [] with ω
    split_ifs <;> positivity
  have he : (∫⁻ ω, failedReward s (fun z => (v z : ℝ≥0∞)) (X 0 ω) ∂μ) =
      ENNReal.ofReal (∫ ω, if s (X 0 ω)=false then (v (X 0 ω) : ℝ) else 0 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hr hn]
    apply lintegral_congr
    intro ω
    by_cases hh : s (X 0 ω)=false <;> simp [failedReward,hh]
  have hfinite : (∫⁻ ω, failedReward s (fun z => (v z : ℝ≥0∞)) (X 0 ω) ∂μ) ≠ ∞ := by
    rw [he]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hi,heq⟩ := totalReward_integrable_and_integral hX hI hD hs
    hv.coe_nnreal_ennreal hp hfinite
  refine ⟨hi,?_⟩
  simpa only [failedReward,apply_ite ENNReal.toReal,ENNReal.toReal_zero,
    ENNReal.coe_toReal] using heq

/-- Positive success probability gives a genuine finite first success a.e.;
this is derived from the finite geometric-count integral, not assumed. -/
theorem first_success_ae (hp : 0 < successProbability μ X s) :
    ∀ᵐ ω ∂μ, ∃ N : ℕ, (∀ i<N, s (X i ω)=false) ∧ s (X N ω)=true := by
  have hfinite : (∫⁻ ω, failureCount X s ω ∂μ) ≠ ∞ := by
    rw [expected_failureCount hX hI hD hs]
    exact ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hp.ne'
  filter_upwards [ae_lt_top' (failureCount_measurable hX hs).aemeasurable hfinite] with ω hω
  have hex : ∃ n, s (X n ω)=true := by
    by_contra hn
    have hf : ∀ n, s (X n ω)=false := by
      intro n
      cases he : s (X n ω) <;> simp_all
    have ht : failureCount X s ω = ∞ := by
      simp only [failureCount,survive_eq_indicator,hf,implies_true,ite_true]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    exact (ne_of_lt hω) ht
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  intro i hi
  have hn := Nat.find_min hex hi
  cases he : s (X i ω) <;> simp_all

end IID
end ItoPort.GeometricTrialReward
