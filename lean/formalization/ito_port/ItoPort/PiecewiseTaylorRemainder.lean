import ItoPort.FiniteKnotCutoff
import ItoPort.PiecewiseTaylor
import ItoPort.TaylorRemainderInMeasure

/-!
# Vanishing Taylor remainder for finitely piecewise `C²` functions

The weighted quadratic-variation hypothesis below identifies the actual
finite sums with actual time integrals for continuous weights. It is the
explicit stochastic input, discharged from the bounded Itô-process results
when assembling a stochastic formula. Near-knot vanishing is not an input:
continuous cutoffs and singleton occupation zero prove it here.

Away from knots, compact `C²` Taylor estimates control the error. Near
knots, the genuine uniform quadratic bound is dominated by the explicit
cutoff-weighted state quadratic variation. A four-tail argument combines
these bounds with genuine first-moment control and path continuity.
-/

noncomputable section

namespace ItoPort.PiecewiseTaylorRemainder

open Set Filter MeasureTheory
open ItoPartitionApproximation TaylorPartition FiniteKnotCutoff
open scoped BigOperators Topology NNReal

/-- Actual Taylor error using the explicitly defined second-derivative
representative, which equals zero at the knots. -/
def remainder (f : ℝ → ℝ) (S : Finset ℝ) (x y : ℝ) : ℝ :=
  f y - f x - deriv f x * (y - x) -
    (1 / 2 : ℝ) * PiecewiseTaylor.secondDerivative f S x * (y - x) ^ 2

/-- The literal finite sum of piecewise Taylor errors. -/
def remainderSum {Ω : Type*} {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (f : ℝ → ℝ) (S : Finset ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, remainder f S (X (p.time i.castSucc) ω) (X (p.time i.succ) ω)

/-- The actual finite weighted sum of squared state increments. -/
def weightedQV {Ω : Type*} {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (W : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, W (X (p.time i.castSucc) ω) *
    increment (TaylorRemainderInMeasure.sample p X ω) i ^ 2

/-- Exact finite telescoping with the knot-zero representative. -/
theorem partition_identity {Ω : Type*} {T : ℝ≥0} {n : ℕ}
    (p : Partition T n) (f : ℝ → ℝ) (S : Finset ℝ)
    (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    f (X T ω) - f (X 0 ω) =
      (∑ i : Fin n, deriv f (X (p.time i.castSucc) ω) *
        increment (TaylorRemainderInMeasure.sample p X ω) i) +
      (∑ i : Fin n, (1 / 2 : ℝ) * PiecewiseTaylor.secondDerivative f S
        (X (p.time i.castSucc) ω) *
        increment (TaylorRemainderInMeasure.sample p X ω) i ^ 2) +
      remainderSum p f S X ω := by
  have htel : (∑ i : Fin n, (f (X (p.time i.succ) ω) -
      f (X (p.time i.castSucc) ω))) = f (X T ω) - f (X 0 ω) := by
    rw [Finset.sum_sub_distrib]
    have h1 := Fin.sum_univ_succ (fun i : Fin (n + 1) => f (X (p.time i) ω))
    have h2 := Fin.sum_univ_castSucc (fun i : Fin (n + 1) => f (X (p.time i) ω))
    rw [p.first] at h1
    rw [p.last] at h2
    linarith
  rw [← htel, remainderSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [remainder, increment, TaylorRemainderInMeasure.sample]
  ring

/-- The actual local remainder is quadratically small away from the knots
and uniformly quadratic near them, with the explicit cutoff separating
the two contributions. -/
theorem exists_remainder_bound_with_cutoff
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K : ℝ≥0}
    (hbound : ∀ z ∈ Icc a b, z ∉ S → |iteratedDeriv 2 f z| ≤ K)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ r > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |y - x| ≤ r →
      |remainder f S x y| ≤ η * (y - x) ^ 2 +
        ((3 / 2 : ℝ) * K + 1) * cutoff S ρ x * (y - x) ^ 2 := by
  obtain ⟨r, hr, _, hlocal⟩ :=
    PiecewiseTaylor.exists_uniform_quadraticRemainder_bound_away hU S hf2 hsub hρ hη
  refine ⟨r, hr, ?_⟩
  intro x hx y hy hxy
  by_cases hnear : ∃ c ∈ S, |x - c| ≤ ρ
  · obtain ⟨c, hc, hxc⟩ := hnear
    have hW := one_le_cutoff_of_near S hρ hc hxc
    have hglobal := PiecewiseTaylor.abs_secondOrderRemainder_le hU hf1 S hf2 hsub
      hbound hx hy
    have hcoeff : (3 / 2 : ℝ) * K ≤ ((3 / 2 : ℝ) * K + 1) * cutoff S ρ x := by
      have hmul := mul_le_mul_of_nonneg_left hW
        (by positivity : 0 ≤ (3 / 2 : ℝ) * K + 1)
      linarith
    have hprod := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (y - x))
    have hsmall := mul_nonneg hη.le (sq_nonneg (y - x))
    dsimp [remainder]
    linarith
  · have hxS : x ∉ S := by
      intro hxS
      exact hnear ⟨x, hxS, by simpa using hρ.le⟩
    have haway : ∀ c ∈ S, ρ ≤ |x - c| := by
      intro c hc
      exact (lt_of_not_ge (fun h => hnear ⟨c, hc, h⟩)).le
    have hlocal' := hlocal x hx haway y hy hxy
    have heq : remainder f S x y = quadraticRemainder f x y := by
      simp only [remainder, quadraticRemainder, PiecewiseTaylor.secondDerivative, ite_eq_right hxS]
    rw [heq]
    have hcut := mul_nonneg
      (mul_nonneg (by positivity : 0 ≤ (3 / 2 : ℝ) * K + 1)
        (cutoff_nonneg S ρ x)) (sq_nonneg (y - x))
    nlinarith [sq_nonneg (y - x)]

/-- The finite-sum error bound follows from the actual local estimates. -/
theorem exists_remainderSum_bound_with_cutoff
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K : ℝ≥0}
    (hbound : ∀ z ∈ Icc a b, z ∉ S → |iteratedDeriv 2 f z| ≤ K)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ r > 0, ∀ {Ω : Type*} {T : ℝ≥0} {n : ℕ} (p : Partition T n)
      (X : ℝ≥0 → Ω → ℝ) (ω : Ω),
      (∀ i, X (p.time i) ω ∈ Icc a b) →
      (maxIncrement (TaylorRemainderInMeasure.sample p X ω) : ℝ) ≤ r →
      |remainderSum p f S X ω| ≤
        η * TaylorRemainderInMeasure.quadraticVariation p X ω +
        ((3 / 2 : ℝ) * K + 1) * weightedQV p (cutoff S ρ) X ω := by
  obtain ⟨r, hr, hb⟩ := exists_remainder_bound_with_cutoff hU hf1 S hf2 hsub hbound hρ hη
  refine ⟨r, hr, ?_⟩
  intro Ω T n p X ω hx hm
  calc
    _ ≤ ∑ i : Fin n, |remainder f S (X (p.time i.castSucc) ω) (X (p.time i.succ) ω)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (η * increment (TaylorRemainderInMeasure.sample p X ω) i ^ 2 +
        ((3 / 2 : ℝ) * K + 1) * cutoff S ρ (X (p.time i.castSucc) ω) *
          increment (TaylorRemainderInMeasure.sample p X ω) i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact hb _ (hx i.castSucc) _ (hx i.succ)
        ((abs_increment_le_maxIncrement _ i).trans hm)
    _ = _ := by
      simp only [TaylorRemainderInMeasure.quadraticVariation, weightedQV,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The four-tail estimate used below. This is a generic interpolation
lemma: its domination hypothesis is discharged by the finite Taylor
estimate, and its two limiting families are actual weighted sums and
actual time integrals. -/
private theorem tendstoInMeasure_of_cutoff_bounds
    (R Q M : ℕ → Ω → ℝ) (V : ℕ → ℕ → Ω → ℝ) (I : ℕ → Ω → ℝ)
    (hQ : ∀ n, Integrable (Q n) μ) (hQnonneg : ∀ n ω, 0 ≤ Q n ω)
    {C : ℝ} (hC : 0 ≤ C) (hQbound : ∀ n, (∫ ω, Q n ω ∂μ) ≤ C)
    (hM : TendstoInMeasure μ M atTop 0)
    (hI : TendstoInMeasure μ I atTop 0)
    (hV : ∀ j, TendstoInMeasure μ (V j) atTop (I j))
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ j, ∀ γ > 0, ∃ r > 0, ∀ n ω, |M n ω| ≤ r →
      |R n ω| ≤ γ * Q n ω + c * V j n ω) :
    TendstoInMeasure μ R atTop 0 := by
  apply tendstoInMeasure_iff_measureReal_norm.2
  intro ε hε
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  apply Metric.tendsto_nhds.2
  intro η hη
  let rQ : ℝ := 4 * (C + 1) / η
  have hrQ : 0 < rQ := by dsimp [rQ]; positivity
  have hrQeq : rQ * (η / 4) = C + 1 := by dsimp [rQ]; field_simp
  have hQsmall : C / rQ < η / 4 := by
    apply (div_lt_iff₀ hrQ).2
    nlinarith
  let γ : ℝ := ε / (4 * (rQ + 1))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγeq : γ * (4 * (rQ + 1)) = ε := by
    exact div_mul_cancel₀ _ (by positivity)
  have hγsmall : γ * rQ < ε / 4 := by nlinarith
  let u : ℝ := ε / (4 * c)
  have hu : 0 < u := by dsimp [u]; positivity
  have hueq : c * u = ε / 4 := by dsimp [u]; field_simp
  have hItail : Tendsto (fun j => μ.real {ω | u ≤ |I j ω|}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.1 hI) u hu
  obtain ⟨j, hj⟩ := (hItail.eventually (gt_mem_nhds (by positivity : 0 < η / 4))).exists
  obtain ⟨r, hr, hb⟩ := hbound j γ hγ
  have hMtail : Tendsto (fun n => μ.real {ω | r ≤ |M n ω|}) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.1 hM) r hr
  have hVtail : Tendsto (fun n => μ.real {ω | u ≤ |V j n ω - I j ω|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using
      (tendstoInMeasure_iff_measureReal_norm.1 (hV j)) u hu
  filter_upwards [hMtail.eventually (gt_mem_nhds (by positivity : 0 < η / 4)),
    hVtail.eventually (gt_mem_nhds (by positivity : 0 < η / 4))] with n hnM hnV
  have hmarkov : μ.real {ω | rQ ≤ Q n ω} < η / 4 := by
    exact ((TightProductLimit.measureReal_ge_le_integral_div (hQ n)
      (ae_of_all μ (hQnonneg n)) hrQ).trans
      (div_le_div_of_nonneg_right (hQbound n) hrQ.le)).trans_lt hQsmall
  have hsub : {ω | ε ≤ |R n ω|} ⊆
      {ω | r ≤ |M n ω|} ∪ ({ω | rQ ≤ Q n ω} ∪
        ({ω | u ≤ |V j n ω - I j ω|} ∪ {ω | u ≤ |I j ω|})) := by
    intro ω hω
    by_cases h1 : r ≤ |M n ω|
    · exact Or.inl h1
    by_cases h2 : rQ ≤ Q n ω
    · exact Or.inr (Or.inl h2)
    by_cases h3 : u ≤ |V j n ω - I j ω|
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : u ≤ |I j ω|
    · exact Or.inr (Or.inr (Or.inr h4))
    have hd := hb n ω (lt_of_not_ge h1).le
    have hq := mul_lt_mul_of_pos_left (lt_of_not_ge h2) hγ
    have hv := mul_lt_mul_of_pos_left (lt_of_not_ge h3) hc
    have hi := mul_lt_mul_of_pos_left (lt_of_not_ge h4) hc
    have hdecomp : c * V j n ω ≤ c * |V j n ω - I j ω| + c * |I j ω| := by
      have hle : V j n ω ≤ |V j n ω - I j ω| + |I j ω| := by
        linarith [le_abs_self (V j n ω - I j ω), le_abs_self (I j ω)]
      nlinarith
    change ε ≤ |R n ω| at hω
    exfalso
    linarith
  have htail : μ.real {ω | ε ≤ |R n ω|} < η := by
    calc
      _ ≤ μ.real ({ω | r ≤ |M n ω|} ∪ ({ω | rQ ≤ Q n ω} ∪
          ({ω | u ≤ |V j n ω - I j ω|} ∪ {ω | u ≤ |I j ω|}))) :=
        measureReal_mono (h₂ := measure_ne_top μ _) hsub
      _ ≤ μ.real {ω | r ≤ |M n ω|} +
          (μ.real {ω | rQ ≤ Q n ω} +
          (μ.real {ω | u ≤ |V j n ω - I j ω|} + μ.real {ω | u ≤ |I j ω|})) := by
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl
          ((measureReal_union_le _ _).trans
            (add_le_add le_rfl (measureReal_union_le _ _))))
      _ < η := by linarith
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using htail

/-- Piecewise-`C²` Taylor remainder sums vanish in measure.

`hweighted` is an explicit stochastic input: continuous-weight quadratic
variation of the actual state converges to its actual time integral.
The conclusion does not assume a near-knot limit or a remainder limit.
Singleton occupation is required only where the density is nonzero. -/
theorem remainderSum_tendstoInMeasure
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf1 : ContDiffOn ℝ 1 f U) (S : Finset ℝ)
    (hf2 : ContDiffOn ℝ 2 f (U \ (S : Set ℝ)))
    {a b : ℝ} (hsub : Icc a b ⊆ U) {K : ℝ≥0}
    (hsecond : ∀ z ∈ Icc a b, z ∉ S → |iteratedDeriv 2 f z| ≤ K)
    {T : ℝ≥0} {m : ℕ → ℕ} (p : ∀ n, Partition T (m n))
    (X v : ℝ≥0 → Ω → ℝ)
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hv : Measurable (fun z : ℝ≥0 × Ω => v z.1 z.2))
    (hcompact : ∀ t ∈ Icc 0 T, ∀ ω, X t ω ∈ Icc a b)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t => X t ω) (Icc 0 T))
    {δ : ℕ → ℝ}
    (hmesh : ∀ n (i : Fin (m n)),
      ((p n).time i.succ : ℝ) - (p n).time i.castSucc ≤ δ n)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hQ : ∀ n, Integrable (TaylorRemainderInMeasure.quadraticVariation (p n) X) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hQbound : ∀ n, (∫ ω, TaylorRemainderInMeasure.quadraticVariation (p n) X ω ∂μ) ≤ C)
    (hvi : ∀ᵐ ω ∂μ, Integrable (fun t => v t ω) (MathFin.ItoIntegralCLM.timeMeasure_T T))
    (hoccupation : ∀ᵐ ω ∂μ, ∀ c ∈ S,
      MathFin.ItoIntegralCLM.timeMeasure_T T {t | X t ω = c ∧ v t ω ≠ 0} = 0)
    (hweighted : ∀ W : ℝ → ℝ, ContinuousOn W (Icc a b) →
      TendstoInMeasure μ (fun n => weightedQV (p n) W X) atTop
        (fun ω => ∫ t, W (X t ω) * v t ω ∂MathFin.ItoIntegralCLM.timeMeasure_T T)) :
    TendstoInMeasure μ (fun n => remainderSum (p n) f S X) atTop 0 := by
  let ρ : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  have hρ : ∀ j, 0 < ρ j := fun j => by dsimp [ρ]; positivity
  have hρlim : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hXt : ∀ t ∈ Icc 0 T, Measurable (X t) :=
    fun t _ => hX.comp (measurable_const.prodMk measurable_id)
  have hM : TendstoInMeasure μ (fun n ω =>
      (maxIncrement (TaylorRemainderInMeasure.sample (p n) X ω) : ℝ)) atTop 0 := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun n => (measurable_coe_nnreal_real.comp
        (TaylorRemainderInMeasure.measurable_maxIncrement (p n) X hXt)).aestronglyMeasurable)
    filter_upwards [hcont] with ω hω
    exact TaylorRemainderInMeasure.maxIncrement_tendsto_zero p X ω hω hmesh hδ
  have hI := FiniteKnotCutoff.integral_cutoff_tendstoInMeasure
    (μ := μ) (τ := MathFin.ItoIntegralCLM.timeMeasure_T T) S hX hv hvi hoccupation hρ hρlim
  apply tendstoInMeasure_of_cutoff_bounds
    (fun n => remainderSum (p n) f S X)
    (fun n => TaylorRemainderInMeasure.quadraticVariation (p n) X)
    (fun n ω => (maxIncrement (TaylorRemainderInMeasure.sample (p n) X ω) : ℝ))
    (fun j n => weightedQV (p n) (cutoff S (ρ j)) X)
    (fun j ω => ∫ t, cutoff S (ρ j) (X t ω) * v t ω
      ∂MathFin.ItoIntegralCLM.timeMeasure_T T)
    hQ (fun n => TaylorRemainderInMeasure.quadraticVariation_nonneg (p n) X)
    hC hQbound hM hI
    (fun j => hweighted _ (continuous_cutoff S (ρ j)).continuousOn)
    (by positivity : 0 < (3 / 2 : ℝ) * K + 1)
  intro j γ hγ
  obtain ⟨r, hr, hb⟩ :=
    exists_remainderSum_bound_with_cutoff hU hf1 S hf2 hsub hsecond (hρ j) hγ
  refine ⟨r, hr, ?_⟩
  intro n ω hm
  exact hb (p n) X ω (fun i => hcompact _ ((p n).node_mem i) ω)
    ((le_abs_self _).trans hm)

end Probability

end ItoPort.PiecewiseTaylorRemainder
