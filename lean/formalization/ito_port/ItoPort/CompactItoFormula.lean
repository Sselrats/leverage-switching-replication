import ItoPort.ItoPartitionEnergy
import ItoPort.TaylorPartition
import ItoPort.TaylorRemainderInMeasure
import ItoPort.BoundedItoPathEnergy
import ItoPort.ItoProductApproximation
import ItoPort.ItoQuadraticVariation
import ItoPort.StateQuadraticVariation

/-!
# The nonlinear Itô formula for a bounded continuous state

Regularity and bounds for the derivative coefficients are derived from `C²`
regularity on an open neighborhood of the compact state range. The terminal
identity is assembled from the actual Itô and drift approximation limits and
the exact finite Taylor identity.
-/

noncomputable section

namespace ItoPort.CompactItoFormula

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation
open scoped NNReal ENNReal BigOperators Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Compact range allows composition with a function which is continuous only
on that range, with no assumption outside the state interval. -/
theorem compact_comp_stronglyAdapted (𝓕 : Filtration ℝ≥0 mΩ)
    {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hcompact : ∀ t ω, X t ω ∈ Icc a b) :
    StronglyAdapted 𝓕 (fun t ω => g (X t ω)) := by
  intro t
  exact ((continuousOn_iff_continuous_domRestrict.1 hg).measurable.comp
    ((hX t).measurable.subtype_mk (p := fun x => x ∈ Icc a b)
      (h := hcompact t))).stronglyMeasurable

/-- The same compact-range composition preserves every continuous path. -/
theorem compact_comp_continuous
    {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b) :
    ∀ ω, Continuous (fun t => g (X t ω)) := by
  intro ω
  exact (continuousOn_iff_continuous_domRestrict.1 hg).comp
    ((hX ω).subtype_mk (fun t => hcompact t ω))

/-- Compactness gives an actual nonnegative bound for a continuous coefficient. -/
theorem exists_compact_abs_bound {a b : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a b, |g x| ≤ K := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxbound : |g x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hx
  exact hxbound.trans (le_max_left _ _)

/-- Ordinary first derivatives are continuous on the compact state range,
including its endpoints. -/
theorem continuousOn_first_deriv {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {a b : ℝ} (hsub : Icc a b ⊆ U) :
    ContinuousOn (deriv f) (Icc a b) :=
  (hf.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hsub

/-- Both derivative bounds are consequences of the single `C²` hypothesis. -/
theorem exists_derivative_bounds {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {a b : ℝ} (hsub : Icc a b ⊆ U) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (∀ x ∈ Icc a b, |deriv f x| ≤ K) ∧
      (∀ x ∈ Icc a b, |iteratedDeriv 2 f x| ≤ L) := by
  obtain ⟨K, hK, hKb⟩ := exists_compact_abs_bound (continuousOn_first_deriv hU hf hsub)
  obtain ⟨L, hL, hLb⟩ := exists_compact_abs_bound
    (TaylorPartition.continuousOn_second_deriv hU hf hsub)
  exact ⟨K, L, hK, hL, hKb, hLb⟩

/-- Every time slice of a strongly predictable real process is measurable,
using the ordinary product sigma algebra. -/
theorem predictable_time_measurable (𝓕 : Filtration ℝ≥0 mΩ)
    {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) (ω : Ω) :
    Measurable (fun t => V t ω) := by
  exact (hV.mono 𝓕.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)

/-- A horizon bound gives genuine time integrability of every predictable
sample path. -/
theorem predictable_path_integrable (𝓕 : Filtration ℝ≥0 mΩ)
    {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) (T : ℝ≥0)
    {K : ℝ} (hbound : ∀ t ∈ Icc 0 T, ∀ ω, |V t ω| ≤ K) (ω : Ω) :
    Integrable (fun t => V t ω) (timeMeasure_T T) := by
  apply (integrable_const K).mono' (predictable_time_measurable 𝓕 hV ω).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simpa only [Real.norm_eq_abs] using hbound t ⟨ht.1.le, ht.2⟩ ω

/-- The actual integral equation splits the first Taylor term into its drift
and noise increments on every finite partition. The second-order term still
uses the actual state increments. -/
theorem partition_identity_of_state_eq {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (f : ℝ → ℝ) (X D M : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = x₀ + D t ω + M t ω) :
    ∀ᵐ ω ∂μ, f (X T ω) - f (X 0 ω) =
      (∑ i : Fin n, deriv f (X (p.time i.castSucc) ω) *
        (D (p.time i.succ) ω - D (p.time i.castSucc) ω)) +
      (∑ i : Fin n, deriv f (X (p.time i.castSucc) ω) *
        (M (p.time i.succ) ω - M (p.time i.castSucc) ω)) +
      (1 / 2 : ℝ) * (∑ i : Fin n, iteratedDeriv 2 f (X (p.time i.castSucc) ω) *
        (X (p.time i.succ) ω - X (p.time i.castSucc) ω) ^ 2) +
      TaylorRemainderInMeasure.remainderSum p f X ω := by
  filter_upwards [heq] with ω hω
  have ht := TaylorRemainderInMeasure.partition_identity p f X ω
  have hfirst :
      (∑ i : Fin n, deriv f (X (p.time i.castSucc) ω) *
        TaylorPartition.increment (TaylorRemainderInMeasure.sample p X ω) i) =
      (∑ i : Fin n, deriv f (X (p.time i.castSucc) ω) *
        (D (p.time i.succ) ω - D (p.time i.castSucc) ω)) +
      (∑ i : Fin n, deriv f (X (p.time i.castSucc) ω) *
        (M (p.time i.succ) ω - M (p.time i.castSucc) ω)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [TaylorPartition.increment, TaylorRemainderInMeasure.sample,
      hω _ (p.node_mem i.succ).2, hω _ (p.node_mem i.castSucc).2]
    ring
  have hsecond :
      (∑ i : Fin n, (1 / 2 : ℝ) * iteratedDeriv 2 f (X (p.time i.castSucc) ω) *
        TaylorPartition.increment (TaylorRemainderInMeasure.sample p X ω) i ^ 2) =
      (1 / 2 : ℝ) * (∑ i : Fin n, iteratedDeriv 2 f (X (p.time i.castSucc) ω) *
        (X (p.time i.succ) ω - X (p.time i.castSucc) ω) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [TaylorPartition.increment, TaylorRemainderInMeasure.sample]
    ring
  rw [hfirst, hsecond] at ht
  exact ht

/-- A finite exact decomposition and four genuine limits in measure identify
the limit almost surely. Subsequence extraction proves this algebraic closure
without assuming measurability or pointwise convergence of the whole sequence. -/
theorem ae_eq_of_four_limits
    {A D Q R : ℕ → Ω → ℝ} {a d q r F : Ω → ℝ}
    (hA : TendstoInMeasure μ A atTop a)
    (hD : TendstoInMeasure μ D atTop d)
    (hQ : TendstoInMeasure μ Q atTop q)
    (hR : TendstoInMeasure μ R atTop r)
    (heq : ∀ k, ∀ᵐ ω ∂μ,
      F ω = A k ω + D k ω + (1 / 2 : ℝ) * Q k ω + R k ω) :
    F =ᵐ[μ] (fun ω => a ω + d ω + (1 / 2 : ℝ) * q ω + r ω) := by
  obtain ⟨n₁, hn₁, h₁⟩ := hA.exists_seq_tendsto_ae
  obtain ⟨n₂, hn₂, h₂⟩ := (hD.comp hn₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨n₃, hn₃, h₃⟩ :=
    (hQ.comp (hn₁.tendsto_atTop.comp hn₂.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨n₄, hn₄, h₄⟩ :=
    (hR.comp (hn₁.tendsto_atTop.comp
      (hn₂.tendsto_atTop.comp hn₃.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [h₁, h₂, h₃, h₄, ae_all_iff.mpr heq] with ω hω₁ hω₂ hω₃ hω₄ hωeq
  have ha := hω₁.comp (hn₂.tendsto_atTop.comp
    (hn₃.tendsto_atTop.comp hn₄.tendsto_atTop))
  have hd := hω₂.comp (hn₃.tendsto_atTop.comp hn₄.tendsto_atTop)
  have hq := hω₃.comp hn₄.tendsto_atTop
  have hlim := ((ha.add hd).add (hq.const_mul (1 / 2 : ℝ))).add hω₄
  have hsame : (fun k => A (n₁ (n₂ (n₃ (n₄ k)))) ω +
      D (n₁ (n₂ (n₃ (n₄ k)))) ω +
      (1 / 2 : ℝ) * Q (n₁ (n₂ (n₃ (n₄ k)))) ω +
      R (n₁ (n₂ (n₃ (n₄ k)))) ω) = fun _ : ℕ => F ω := by
    funext k
    exact (hωeq _).symm
  change Tendsto (fun k => A (n₁ (n₂ (n₃ (n₄ k)))) ω +
      D (n₁ (n₂ (n₃ (n₄ k)))) ω +
      (1 / 2 : ℝ) * Q (n₁ (n₂ (n₃ (n₄ k)))) ω +
      R (n₁ (n₂ (n₃ (n₄ k)))) ω) atTop _ at hlim
  rw [hsame] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Addition is continuous for convergence in measure of real random
variables, including variables whose limits need not be constants. -/
theorem add_tendstoInMeasure [IsFiniteMeasure μ]
    {A D : ℕ → Ω → ℝ} {a d : Ω → ℝ}
    (hA : TendstoInMeasure μ A atTop a)
    (hD : TendstoInMeasure μ D atTop d) :
    TendstoInMeasure μ (fun k ω => A k ω + D k ω) atTop (fun ω => a ω + d ω) := by
  apply tendstoInMeasure_iff_measureReal_norm.mpr
  intro ε hε
  simp only [Real.norm_eq_abs]
  have ha := (tendstoInMeasure_iff_measureReal_norm.mp hA) (ε / 2) (half_pos hε)
  have hd := (tendstoInMeasure_iff_measureReal_norm.mp hD) (ε / 2) (half_pos hε)
  simp only [Real.norm_eq_abs] at ha hd
  apply squeeze_zero (fun _ => measureReal_nonneg) _
    (by simpa only [zero_add] using ha.add hd)
  intro k
  calc
    _ ≤ μ.real ({ω | ε / 2 ≤ |A k ω - a ω|} ∪ {ω | ε / 2 ≤ |D k ω - d ω|}) := by
      apply measureReal_mono (h₂ := measure_ne_top μ _)
      intro ω hω
      change ε ≤ |A k ω + D k ω - (a ω + d ω)| at hω
      by_cases h : ε / 2 ≤ |A k ω - a ω|
      · exact Or.inl h
      right
      have he : A k ω + D k ω - (a ω + d ω) =
          (A k ω - a ω) + (D k ω - d ω) := by ring
      rw [he] at hω
      have hb := abs_add_le (A k ω - a ω) (D k ω - d ω)
      change ε / 2 ≤ |D k ω - d ω|
      linarith
    _ ≤ _ := measureReal_union_le _ _

/-- A vanishing perturbation preserves a real limit in measure. -/
theorem tendstoInMeasure_of_difference [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hY : TendstoInMeasure μ Y atTop Z)
    (hdiff : TendstoInMeasure μ (fun k ω => X k ω - Y k ω) atTop 0) :
    TendstoInMeasure μ X atTop Z := by
  have h := add_tendstoInMeasure hdiff hY
  apply h.congr
  · intro k
    exact Eventually.of_forall fun ω => sub_add_cancel _ _
  · exact Eventually.of_forall fun ω => zero_add _

variable [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The actual state equation and bounded drift discharge the genuine energy
hypotheses of the compact Taylor remainder theorem. -/
theorem actual_remainder_tendstoInMeasure
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {a b : ℝ} (hsub : Icc a b ⊆ U)
    (X β : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hXmeas : ∀ t, Measurable (X t))
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hβ : IsStronglyPredictable (augFiltration (μ := μ) hBmeas) β)
    {K : ℝ} (hK : 0 ≤ K) (hβbound : ∀ t ∈ Icc 0 T, ∀ ω, |β t ω| ≤ K)
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + DriftQuadraticVariation.drift (fun s => β s ω) t +
        itoContinuousMod T hBmeas φ t ω) :
    TendstoInMeasure μ (fun k =>
      TaylorRemainderInMeasure.remainderSum (Partition.uniform T k) f X) atTop 0 := by
  obtain ⟨L, _, hL⟩ := exists_compact_abs_bound (a := a) (b := b)
    (g := id) continuousOn_id
  have hXbound : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ L :=
    fun t _ ω => hL _ (hcompact t ω)
  have hbmeas (ω : Ω) :
      AEStronglyMeasurable (fun s => β s ω) (timeMeasure_T T) :=
    (predictable_time_measurable _ hβ ω).aestronglyMeasurable
  have hbbound (ω : Ω) : ∀ᵐ s ∂timeMeasure_T T, |β s ω| ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hβbound s ⟨hs.1.le, hs.2⟩ ω
  apply TaylorRemainderInMeasure.uniform_remainderSum_tendstoInMeasure hU hf hsub T X
    (fun t _ => hXmeas t) (fun t _ ω => hcompact t ω)
    (Eventually.of_forall fun ω => (hXcont ω).continuousOn)
  · intro k
    change Integrable (BoundedItoPathEnergy.stateQV (Partition.uniform T k) X) μ
    exact BoundedItoPathEnergy.stateQV_integrable (Partition.uniform T k) X hXmeas hXbound
  · exact (by positivity : 0 ≤ 2 * K ^ 2 * (T : ℝ) ^ 2 + 2 * ‖φ‖ ^ 2)
  · intro k
    simpa only [TaylorRemainderInMeasure.quadraticVariation,
      TaylorRemainderInMeasure.sample, TaylorPartition.increment,
      BoundedItoPathEnergy.stateQV] using
      BoundedItoPathEnergy.integral_stateQV_le hB hBmeas hBcont
        (Partition.uniform T k) X β x₀ φ hXmeas hXbound hK hbmeas hbbound heq

/-- The actual nonlinear Itô formula at an arbitrary fixed finite horizon.

The state stays in a fixed compact interval and satisfies the actual integral
equation on a common full-measure event. Drift and diffusion are bounded,
augmented-adapted and left-continuous. No change-of-variables formula,
quadratic-variation limit, Taylor remainder limit, or derivative-coefficient
regularity is assumed. The returned integrand is the constructed raw
predictable class of `f'(X) * σ`. -/
theorem terminal_formula
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    {a b : ℝ} (hsub : Icc a b ⊆ U)
    (X β σ : ℝ≥0 → Ω → ℝ) (x₀ : ℝ)
    (hX : StronglyAdapted (augFiltration (μ := μ) hBmeas) X)
    (hXcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hβ : StronglyAdapted (augFiltration (μ := μ) hBmeas) β)
    (hβleft : ∀ ω, IsLeftContinuous (fun t => β t ω))
    (hσ : StronglyAdapted (augFiltration (μ := μ) hBmeas) σ)
    (hσleft : ∀ ω, IsLeftContinuous (fun t => σ t ω))
    {Kβ Kσ : ℝ} (hKβ : 0 ≤ Kβ) (hKσ : 0 ≤ Kσ)
    (hβbound : ∀ t ∈ Icc 0 T, ∀ ω, |β t ω| ≤ Kβ)
    (hσbound : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ Kσ)
    (heq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      X t ω = x₀ + DriftQuadraticVariation.drift (fun s => β s ω) t +
        itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound) t ω) :
    ∃ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
      ⇑ψ =ᵐ[(timeMeasure_T T).prod μ]
        (fun z => deriv f (X z.1 z.2) * σ z.1 z.2) ∧
      ∀ᵐ ω ∂μ, f (X T ω) = f (X 0 ω) +
        (∫ s, deriv f (X s ω) * β s ω +
          (1 / 2 : ℝ) * iteratedDeriv 2 f (X s ω) * σ s ω ^ 2 ∂timeMeasure_T T) +
        itoContinuousMod T hBmeas ψ T ω := by
  let 𝓕 := augFiltration (μ := μ) hBmeas
  let H : ℝ≥0 → Ω → ℝ := fun t ω => deriv f (X t ω)
  let W : ℝ≥0 → Ω → ℝ := fun t ω => iteratedDeriv 2 f (X t ω)
  have hH : StronglyAdapted 𝓕 H :=
    compact_comp_stronglyAdapted 𝓕 (continuousOn_first_deriv hU hf hsub) hX hcompact
  have hW : StronglyAdapted 𝓕 W :=
    compact_comp_stronglyAdapted 𝓕
      (TaylorPartition.continuousOn_second_deriv hU hf hsub) hX hcompact
  have hHcont : ∀ ω, Continuous (fun t => H t ω) :=
    compact_comp_continuous (continuousOn_first_deriv hU hf hsub) hXcont hcompact
  have hWcont : ∀ ω, Continuous (fun t => W t ω) :=
    compact_comp_continuous (TaylorPartition.continuousOn_second_deriv hU hf hsub)
      hXcont hcompact
  have hHl : ∀ ω, IsLeftContinuous (fun t => H t ω) :=
    fun ω t => (hHcont ω).continuousAt.continuousWithinAt
  have hWl : ∀ ω, IsLeftContinuous (fun t => W t ω) :=
    fun ω t => (hWcont ω).continuousAt.continuousWithinAt
  obtain ⟨K, L, hK, hL, hKb, hLb⟩ := exists_derivative_bounds hU hf hsub
  have hHb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K :=
    fun t _ ω => hKb _ (hcompact t ω)
  have hWb : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω| ≤ L :=
    fun t _ ω => hLb _ (hcompact t ω)
  have hHp := hH.isStronglyPredictable_of_leftContinuous hHl
  have hWp := hW.isStronglyPredictable_of_leftContinuous hWl
  have hβp := hβ.isStronglyPredictable_of_leftContinuous hβleft
  have hσp := hσ.isStronglyPredictable_of_leftContinuous hσleft
  let φ := coefficientClass T hBmeas σ hσ hσleft hσbound
  let ψ := ItoProductApproximation.productClass T hBmeas H σ hHp hσp hK hHb hσbound
  let M := itoContinuousMod T hBmeas φ
  let D : ℝ≥0 → Ω → ℝ := fun t ω => DriftQuadraticVariation.drift (fun s => β s ω) t
  have hnoise := ItoProductApproximation.incrementSum_tendstoInMeasure
    (Partition.uniform T) hBmeas H σ hH hHl hσp hK hKσ hHb hσbound
    (fun k i => (Partition.uniform_cell_length T k i).le)
    (Partition.uniform_mesh_tendsto T) hB hBcont
  change TendstoInMeasure μ
    (fun k => ItoProductApproximation.incrementSum (Partition.uniform T k) H M)
    atTop (itoContinuousMod T hBmeas ψ T) at hnoise
  have hdrift := ItoProductApproximation.drift_incrementSum_tendstoInMeasure
    (Partition.uniform T) hBmeas H β hH hHl hβp hK hKβ hHb hβbound
    (fun k i => (Partition.uniform_cell_length T k i).le)
    (Partition.uniform_mesh_tendsto T)
  have hnoiseQV := ItoQuadraticVariation.weightedQV_uniform_tendsto
    hB T hBmeas hBcont σ hσ hσleft hKσ hσbound W hW hWl hL hWb
  have hXmeas (t : ℝ≥0) : Measurable (X t) :=
    ((hX t).mono (𝓕.le t)).measurable
  obtain ⟨LX, _, hLX⟩ := exists_compact_abs_bound (a := a) (b := b)
    (g := id) continuousOn_id
  have hXbound : ∀ t ∈ Icc 0 T, ∀ ω, |X t ω| ≤ LX :=
    fun t _ ω => hLX _ (hcompact t ω)
  have hbmeas (ω : Ω) :
      AEStronglyMeasurable (fun s => β s ω) (timeMeasure_T T) :=
    (predictable_time_measurable 𝓕 hβp ω).aestronglyMeasurable
  have hbbound (ω : Ω) : ∀ᵐ s ∂timeMeasure_T T, |β s ω| ≤ Kβ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hβbound s ⟨hs.1.le, hs.2⟩ ω
  have hQVdiff := StateQuadraticVariation.weighted_state_noise_difference_tendsto
    hB hBmeas hBcont (Partition.uniform T) X β x₀ φ hXmeas hXbound hKβ
    hbmeas hbbound heq
    (fun k i ω => W ((Partition.uniform T k).time i.castSucc) ω) hL
    (fun k => Eventually.of_forall fun ω i =>
      hWb _ ((Partition.uniform T k).node_mem i.castSucc) ω)
    (ItoQuadraticVariation.uniform_maxMesh_tendsto T)
  have hstateQV : TendstoInMeasure μ
      (fun k => ItoQuadraticVariation.weightedQV (Partition.uniform T k) W X) atTop
      (fun ω => ∫ s, W s ω * σ s ω ^ 2 ∂timeMeasure_T T) := by
    apply tendstoInMeasure_of_difference hnoiseQV
    simpa only [ItoQuadraticVariation.weightedQV, ItoQuadraticVariation.increment] using hQVdiff
  have hrem := actual_remainder_tendstoInMeasure hB T hBmeas hBcont hU hf hsub
    X β x₀ hXmeas hXcont hcompact hβp hKβ hβbound φ heq
  have hid (k : ℕ) : ∀ᵐ ω ∂μ, f (X T ω) - f (X 0 ω) =
      ItoProductApproximation.incrementSum (Partition.uniform T k) H D ω +
      ItoProductApproximation.incrementSum (Partition.uniform T k) H M ω +
      (1 / 2 : ℝ) * ItoQuadraticVariation.weightedQV (Partition.uniform T k) W X ω +
      TaylorRemainderInMeasure.remainderSum (Partition.uniform T k) f X ω := by
    simpa only [ItoProductApproximation.incrementSum, ItoQuadraticVariation.weightedQV,
      ItoQuadraticVariation.increment, H, W] using
      partition_identity_of_state_eq (Partition.uniform T k) f X D M x₀ heq
  have hterminal := ae_eq_of_four_limits hdrift hnoise hstateQV hrem hid
  refine ⟨ψ, ?_, ?_⟩
  · exact ItoProductApproximation.productClass_ae_eq T hBmeas H σ hHp hσp hK hHb hσbound
  · filter_upwards [hterminal] with ω hω
    have hDbound : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω * β t ω| ≤ K * Kβ := by
      intro t ht ω
      rw [abs_mul]
      exact mul_le_mul (hHb t ht ω) (hβbound t ht ω) (abs_nonneg _) hK
    have hDint := predictable_path_integrable 𝓕 (hHp.mul hβp) T hDbound ω
    change Integrable (fun t => H t ω * β t ω) (timeMeasure_T T) at hDint
    have hZ : StronglyAdapted 𝓕 (fun t ω => W t ω * σ t ω ^ 2) :=
      fun t => (hW t).mul ((hσ t).pow 2)
    have hZl : ∀ ω, IsLeftContinuous (fun t => W t ω * σ t ω ^ 2) :=
      fun ω t => (hWl ω t).mul ((hσleft ω t).pow 2)
    have hZbound : ∀ t ∈ Icc 0 T, ∀ ω, |W t ω * σ t ω ^ 2| ≤ L * Kσ ^ 2 := by
      intro t ht ω
      rw [abs_mul, abs_pow, sq_abs]
      apply mul_le_mul (hWb t ht ω) _ (sq_nonneg _) hL
      nlinarith [hσbound t ht ω, sq_abs (σ t ω), abs_nonneg (σ t ω)]
    have hZint := predictable_path_integrable 𝓕
      (hZ.isStronglyPredictable_of_leftContinuous hZl) T hZbound ω
    have hint :
        (∫ s, deriv f (X s ω) * β s ω +
          (1 / 2 : ℝ) * iteratedDeriv 2 f (X s ω) * σ s ω ^ 2 ∂timeMeasure_T T) =
        (∫ s, H s ω * β s ω ∂timeMeasure_T T) +
          (1 / 2 : ℝ) * (∫ s, W s ω * σ s ω ^ 2 ∂timeMeasure_T T) := by
      calc
        _ = ∫ s, H s ω * β s ω +
            (1 / 2 : ℝ) * (W s ω * σ s ω ^ 2) ∂timeMeasure_T T := by
          apply integral_congr_ae
          exact Eventually.of_forall fun s => by dsimp [H, W]; ring
        _ = _ := by rw [integral_add hDint (hZint.const_mul (1 / 2 : ℝ)), integral_const_mul]
    rw [hint]
    change f (X T ω) - f (X 0 ω) =
      (∫ s, H s ω * β s ω ∂timeMeasure_T T) + itoContinuousMod T hBmeas ψ T ω +
        (1 / 2 : ℝ) * (∫ s, W s ω * σ s ω ^ 2 ∂timeMeasure_T T) + 0 at hω
    linarith

end ItoPort.CompactItoFormula
