import ItoPort.ItoProductApproximation

/-!
# Left quadrature through a state-space exceptional set

A continuous adapted state and a measurable bounded coefficient which is
continuous away from an unoccupied set give actual left-step convergence.
The composed coefficient need not have left-continuous sample paths.
Predictability follows by measurable composition, while convergence uses
continuity only at the product-a.e. state actually visited.

The exceptional-set occupation assertion is explicit; it is intended to be
supplied by singleton occupation and localization. No desired L² limit or
left continuity of the exceptional composition is assumed.
-/

noncomputable section

namespace ItoPort.ExceptionalQuadrature

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation
open scoped NNReal ENNReal BigOperators Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The actual left endpoint of the unique partition cell containing `t`. -/
def leftTime {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (t : ℝ≥0) (ht : t ∈ Ioc 0 T) : ℝ≥0 :=
  p.time (Classical.choose (p.exists_cell ht)).castSucc

theorem leftTime_lt {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (t : ℝ≥0) (ht : t ∈ Ioc 0 T) : leftTime p t ht < t :=
  (Classical.choose_spec (p.exists_cell ht)).1

theorem leftStep_eq_leftTime {T : ℝ≥0} {n : ℕ} (p : Partition T n)
    (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ht : t ∈ Ioc 0 T) (ω : Ω) :
    leftStep p H t ω = H (leftTime p t ht) ω :=
  leftStep_eq_of_mem p H (Classical.choose_spec (p.exists_cell ht)) ω

/-- Vanishing actual mesh forces the selected left endpoints to the sample
time; no regularity of the coefficient is involved in this assertion. -/
theorem leftTime_tendsto {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) {t : ℝ≥0} (ht : t ∈ Ioc 0 T) :
    Tendsto (fun k => leftTime (p k) t ht) atTop (𝓝 t) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hδ.eventually (eventually_lt_nhds hε)] with k hk
  let i := Classical.choose ((p k).exists_cell ht)
  have hi := Classical.choose_spec ((p k).exists_cell ht)
  change |((p k).time i.castSucc : ℝ) - (t : ℝ)| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hi.1.le))]
  have htr : (t : ℝ) ≤ (p k).time i.succ := NNReal.coe_le_coe.mpr hi.2
  linarith [hmesh k i]

theorem uniform_leftTime_tendsto {T t : ℝ≥0} (ht : t ∈ Ioc 0 T) :
    Tendsto (fun k => leftTime (Partition.uniform T k) t ht) atTop (𝓝 t) :=
  leftTime_tendsto (Partition.uniform T)
    (fun k i => (Partition.uniform_cell_length T k i).le) (Partition.uniform_mesh_tendsto T) ht

/-- Measurable composition preserves adaptedness, including a coefficient
whose values were set to zero at finitely many contacts. -/
theorem comp_stronglyAdapted (𝓕 : Filtration ℝ≥0 mΩ) {g : ℝ → ℝ}
    (hg : Measurable g) {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (fun t ω => g (X t ω)) :=
  fun t => (hg.comp (hX t).measurable).stronglyMeasurable

/-- Predictability uses measurable composition with the continuous adapted
state, and does not use left continuity of `g ∘ X`. -/
theorem comp_stronglyPredictable (𝓕 : Filtration ℝ≥0 mΩ) {g : ℝ → ℝ}
    (hg : Measurable g) {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hcont : ∀ ω, Continuous (fun t => X t ω)) :
    IsStronglyPredictable 𝓕 (fun t ω => g (X t ω)) :=
  (hg.comp (CIRPredictable.state_stronglyPredictable hX hcont).measurable).stronglyMeasurable

/-- At any state where `g` is continuous, the literal left samples converge.
Values at exceptional states at earlier partition nodes are allowed. -/
theorem leftStep_comp_tendsto {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    {X : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (fun t => X t ω))
    {g : ℝ → ℝ} {t : ℝ≥0} (ht : t ∈ Ioc 0 T) (ω : Ω)
    (hg : ContinuousAt g (X t ω)) :
    Tendsto (fun k => leftStep (p k) (fun s ω => g (X s ω)) t ω)
      atTop (𝓝 (g (X t ω))) := by
  simp_rw [leftStep_eq_leftTime (H := fun s ω => g (X s ω)) _ _ ht ω]
  exact hg.tendsto.comp ((hcont ω).continuousAt.tendsto.comp (leftTime_tendsto p hmesh hδ ht))

section Product

variable [IsFiniteMeasure μ] {T : ℝ≥0} {m : ℕ → ℕ}
    (p : ∀ k, Partition T (m k)) {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    {a b : ℝ} {g : ℝ → ℝ} {S : Set ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hgc : ∀ x ∈ Icc a b, x ∉ S → ContinuousAt g x)
    (havoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ, X z.1 z.2 ∉ S)

include hmesh hδ hcont hcompact hgc havoid in
/-- Product-a.e. avoidance is exactly the needed hypothesis, instead of a
false assertion that the exceptional composition has continuous paths. -/
theorem leftStep_comp_ae_tendsto :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun k => leftStep (p k) (fun t ω => g (X t ω)) z.1 z.2)
        atTop (𝓝 (g (X z.1 z.2))) := by
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht, havoid] with z hz ha
  exact leftStep_comp_tendsto p hmesh hδ hcont hz z.2
    (hgc _ (hcompact z.1 z.2) ha)

variable (𝓕 : Filtration ℝ≥0 mΩ) (hg : Measurable g) (hX : StronglyAdapted 𝓕 X)
    {K : ℝ} (hK : 0 ≤ K) (hgb : ∀ x ∈ Icc a b, |g x| ≤ K)

include hcont hcompact hg hX hgb in
theorem comp_memLp :
    MemLp (fun z : ℝ≥0 × Ω => g (X z.1 z.2)) 2 ((timeMeasure_T T).prod μ) :=
  bounded_memLp 𝓕 _ (comp_stronglyPredictable 𝓕 hg hX hcont)
    (fun t _ ω => hgb _ (hcompact t ω))

private theorem bounded_square_error_tendsto
    {H : ℝ≥0 → Ω → ℝ} (hH : StronglyAdapted 𝓕 H) (hp : IsStronglyPredictable 𝓕 H)
    {L : ℝ} (hL : 0 ≤ L) (hb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ L)
    (hlim : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun k => leftStep (p k) H z.1 z.2) atTop (𝓝 (H z.1 z.2))) :
    Tendsto (fun k => ∫ z, (leftStep (p k) H z.1 z.2 - H z.1 z.2) ^ 2
      ∂(timeMeasure_T T).prod μ) atTop (𝓝 0) := by
  have hm := (hp.mono 𝓕.predictable_le_prod).aestronglyMeasurable
    (μ := (timeMeasure_T T).prod μ)
  have hmn (k : ℕ) := ((leftStep_stronglyPredictable (p k) 𝓕 H hH hb).mono
    𝓕.predictable_le_prod).aestronglyMeasurable (μ := (timeMeasure_T T).prod μ)
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hbd (k : ℕ) : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      ‖(leftStep (p k) H z.1 z.2 - H z.1 z.2) ^ 2‖ ≤ (2 * L) ^ 2 := by
    filter_upwards [ht] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hs := leftStep_abs_le (p k) H hL hb z.1 z.2
    have hh := hb z.1 ⟨hz.1.le, hz.2⟩ z.2
    have hd : |leftStep (p k) H z.1 z.2 - H z.1 z.2| ≤ 2 * L :=
      (abs_sub _ _).trans (by linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hsq : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun k => (leftStep (p k) H z.1 z.2 - H z.1 z.2) ^ 2)
        atTop (𝓝 0) := by
    filter_upwards [hlim] with z hz
    simpa using (hz.sub (tendsto_const_nhds (x := H z.1 z.2))).pow 2
  simpa +unfoldPartialApp only [Function.uncurry_def, Pi.sub_apply, Pi.pow_apply, integral_zero] using
    tendsto_integral_of_dominated_convergence (fun _ => (2 * L) ^ 2)
      (fun k => ((hmn k).sub hm).pow 2) (integrable_const _) hbd hsq

include hmesh hδ hcont hcompact hgc havoid hg hX hK hgb in
/-- Genuine product mean-square convergence, with constant domination
derived from the compact-range bound. -/
theorem leftStep_comp_square_error_tendsto :
    Tendsto (fun k => ∫ z,
      (leftStep (p k) (fun t ω => g (X t ω)) z.1 z.2 - g (X z.1 z.2)) ^ 2
        ∂(timeMeasure_T T).prod μ) atTop (𝓝 0) :=
  bounded_square_error_tendsto p 𝓕 (comp_stronglyAdapted 𝓕 hg hX)
    (comp_stronglyPredictable 𝓕 hg hX hcont) hK (fun t _ ω => hgb _ (hcompact t ω))
    (leftStep_comp_ae_tendsto p hmesh hδ hcont hcompact hgc havoid)

end Product

section Drift

variable [IsProbabilityMeasure μ] {T : ℝ≥0} {m : ℕ → ℕ}

/-- Genuine product L² gives genuine L² time integrals and controls their
difference. This is the finite-horizon Cauchy--Schwarz/Fubini step. -/
theorem drift_error_le {U V : ℝ≥0 × Ω → ℝ}
    (hU : MemLp U 2 ((timeMeasure_T T).prod μ))
    (hV : MemLp V 2 ((timeMeasure_T T).prod μ)) :
    (∫ ω, ((∫ t, U (t, ω) ∂timeMeasure_T T) -
      ∫ t, V (t, ω) ∂timeMeasure_T T) ^ 2 ∂μ) ≤
      (T : ℝ) * ∫ z, (U z - V z) ^ 2 ∂(timeMeasure_T T).prod μ := by
  have he : (fun ω => (∫ t, U (t, ω) ∂timeMeasure_T T) -
      ∫ t, V (t, ω) ∂timeMeasure_T T) =ᵐ[μ]
      fun ω => ∫ t, U (t, ω) - V (t, ω) ∂timeMeasure_T T := by
    filter_upwards [(hU.integrable (by norm_num)).prod_left_ae,
      (hV.integrable (by norm_num)).prod_left_ae] with ω hu hv
    exact (integral_sub hu hv).symm
  calc
    _ = ∫ ω, (∫ t, U (t, ω) - V (t, ω) ∂timeMeasure_T T) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with ω hω
      rw [hω]
    _ ≤ _ := (SolutionDifferenceEnergy.drift_integral_moments T (hU.sub hV)).2

variable (p : ∀ k, Partition T (m k)) {δ : ℕ → ℝ}
    (hmesh : ∀ k (i : Fin (m k)),
      ((p k).time i.succ : ℝ) - (p k).time i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    {a b : ℝ} {g : ℝ → ℝ} {S : Set ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous (fun t => X t ω))
    (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hgc : ∀ x ∈ Icc a b, x ∉ S → ContinuousAt g x)
    (havoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ, X z.1 z.2 ∉ S)
    (𝓕 : Filtration ℝ≥0 mΩ) (hg : Measurable g) (hX : StronglyAdapted 𝓕 X)
    {K : ℝ} (hK : 0 ≤ K) (hgb : ∀ x ∈ Icc a b, |g x| ≤ K)

include hmesh hδ hcont hcompact hgc havoid hg hX hK hgb in
/-- Actual finite left quadrature sums converge in mean square to the time
integral. The state-space exceptional values are not sampled away by fiat. -/
theorem quadrature_square_error_tendsto :
    Tendsto (fun k => ∫ ω,
      ((∑ i : Fin (m k), g (X ((p k).time i.castSucc) ω) *
        (((p k).time i.succ : ℝ) - (p k).time i.castSucc)) -
        ∫ t, g (X t ω) ∂timeMeasure_T T) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hV := comp_memLp hcont hcompact 𝓕 hg hX hgb (T := T) (μ := μ)
  have hU (k : ℕ) := leftStep_memLp (μ := μ) (p k) 𝓕
    (fun t ω => g (X t ω)) (comp_stronglyAdapted 𝓕 hg hX) hK
    (fun t _ ω => hgb _ (hcompact t ω))
  have hb (k : ℕ) := drift_error_le (hU k) hV
  simp only [Function.uncurry_def, integral_leftStep] at hb
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hb
  simpa only [mul_zero] using
    (leftStep_comp_square_error_tendsto p hmesh hδ hcont hcompact hgc havoid
      𝓕 hg hX hK hgb).const_mul (T : ℝ)

include hmesh hδ hcont hcompact hgc hg hX hK hgb in
/-- An arbitrary bounded predictable multiplier is kept at the actual time.
It does not need any sample-path continuity. Avoidance is needed only where
the multiplier is nonzero, so a stopped state may remain at a contact. -/
theorem weighted_product_square_error_tendsto
    (V : ℝ≥0 → Ω → ℝ) (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (hVb : ∀ t ∈ Icc 0 T, ∀ ω, |V t ω| ≤ C)
    (hweightedAvoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ, V z.1 z.2 ≠ 0 → X z.1 z.2 ∉ S) :
    Tendsto (fun k => ∫ z,
      (leftStep (p k) (fun t ω => g (X t ω)) z.1 z.2 * V z.1 z.2 -
        g (X z.1 z.2) * V z.1 z.2) ^ 2 ∂(timeMeasure_T T).prod μ)
      atTop (𝓝 0) := by
  let H := fun t ω => g (X t ω)
  have hHa : StronglyAdapted 𝓕 H := comp_stronglyAdapted 𝓕 hg hX
  have hHp : IsStronglyPredictable 𝓕 H := comp_stronglyPredictable 𝓕 hg hX hcont
  have hHb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K :=
    fun t _ ω => hgb _ (hcompact t ω)
  have hU (k : ℕ) := ItoProductApproximation.product_memLp (μ := μ) T 𝓕 (leftStep (p k) H) V
      (leftStep_stronglyPredictable (p k) 𝓕 H hHa hHb) hV hK
      (fun t _ ω => leftStep_abs_le (p k) H hK hHb t ω) hVb
  have hW := ItoProductApproximation.product_memLp (μ := μ) T 𝓕 H V hHp hV hK hHb hVb
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hbd (k : ℕ) : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      ‖(leftStep (p k) H z.1 z.2 * V z.1 z.2 - H z.1 z.2 * V z.1 z.2) ^ 2‖ ≤
        (2 * K * C) ^ 2 := by
    filter_upwards [ht] with z hz
    have hdiff : |leftStep (p k) H z.1 z.2 - H z.1 z.2| ≤ 2 * K := by
      exact (abs_sub _ _).trans (by
        linarith [leftStep_abs_le (p k) H hK hHb z.1 z.2, hHb z.1 ⟨hz.1.le, hz.2⟩ z.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hmul := mul_le_mul hdiff (hVb z.1 ⟨hz.1.le, hz.2⟩ z.2)
      (abs_nonneg _) (by positivity : 0 ≤ 2 * K)
    rw [← abs_mul, sub_mul] at hmul
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmul 2
  have hlim : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun k =>
        (leftStep (p k) H z.1 z.2 * V z.1 z.2 - H z.1 z.2 * V z.1 z.2) ^ 2)
        atTop (𝓝 0) := by
    filter_upwards [ht, hweightedAvoid] with z hz ha
    by_cases hv : V z.1 z.2 = 0
    · simp only [hv, mul_zero, sub_self, zero_pow (show (2 : ℕ) ≠ 0 by decide)]
      exact tendsto_const_nhds
    · have hc := leftStep_comp_tendsto p hmesh hδ hcont hz z.2
        (hgc _ (hcompact z.1 z.2) (ha hv))
      simpa only [H, sub_self, zero_pow (show (2 : ℕ) ≠ 0 by decide)] using
        ((hc.mul_const (V z.1 z.2)).sub
          (tendsto_const_nhds (x := H z.1 z.2 * V z.1 z.2))).pow 2
  simpa only [Pi.sub_apply, Pi.pow_apply, integral_zero] using
    tendsto_integral_of_dominated_convergence (fun _ => (2 * K * C) ^ 2)
      (fun k => ((hU k).aestronglyMeasurable.sub hW.aestronglyMeasurable).pow 2)
      (integrable_const _) hbd hlim

include hmesh hδ hcont hcompact hgc hg hX hK hgb in
/-- The actual drift integrals with unsampled bounded predictable multiplier
converge in mean square; both path integrals have genuine L² membership. -/
theorem weighted_drift_square_error_tendsto
    (V : ℝ≥0 → Ω → ℝ) (hV : IsStronglyPredictable 𝓕 V) {C : ℝ}
    (hVb : ∀ t ∈ Icc 0 T, ∀ ω, |V t ω| ≤ C)
    (hweightedAvoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ, V z.1 z.2 ≠ 0 → X z.1 z.2 ∉ S) :
    Tendsto (fun k => ∫ ω,
      ((∫ t, leftStep (p k) (fun s ω => g (X s ω)) t ω * V t ω ∂timeMeasure_T T) -
        ∫ t, g (X t ω) * V t ω ∂timeMeasure_T T) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hH := comp_stronglyAdapted 𝓕 hg hX
  have hp := comp_stronglyPredictable 𝓕 hg hX hcont
  have hHb : ∀ t ∈ Icc 0 T, ∀ ω, |g (X t ω)| ≤ K :=
    fun t _ ω => hgb _ (hcompact t ω)
  have hW := ItoProductApproximation.product_memLp (μ := μ) T 𝓕 _ V hp hV hK hHb hVb
  have hU (k : ℕ) := ItoProductApproximation.product_memLp (μ := μ) T 𝓕
    (leftStep (p k) (fun t ω => g (X t ω))) V
    (leftStep_stronglyPredictable (p k) 𝓕 _ hH hHb) hV hK
    (fun t _ ω => leftStep_abs_le (p k) _ hK hHb t ω) hVb
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun k => drift_error_le (hU k) hW)
  simpa only [mul_zero] using
    (weighted_product_square_error_tendsto p hmesh hδ hcont hcompact hgc
      𝓕 hg hX hK hgb V hV hVb hweightedAvoid).const_mul (T : ℝ)

include hmesh hδ hcont hcompact hgc hg hX hK hgb in
/-- If the volatility itself has left-continuous paths, the literal left
sampling of its square is justified too. This extra regularity is not
inferred from predictability alone. -/
theorem variance_quadrature_square_error_tendsto
    (σ : ℝ≥0 → Ω → ℝ) (hσ : StronglyAdapted 𝓕 σ)
    (hσl : ∀ ω, IsLeftContinuous (fun t => σ t ω)) {C : ℝ}
    (hσb : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C)
    (hweightedAvoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      (σ z.1 z.2) ^ 2 ≠ 0 → X z.1 z.2 ∉ S) :
    Tendsto (fun k => ∫ ω,
      ((∑ i : Fin (m k), (g (X ((p k).time i.castSucc) ω) *
        (σ ((p k).time i.castSucc) ω) ^ 2) *
          (((p k).time i.succ : ℝ) - (p k).time i.castSucc)) -
        ∫ t, g (X t ω) * (σ t ω) ^ 2 ∂timeMeasure_T T) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let H := fun t ω => g (X t ω) * (σ t ω) ^ 2
  have hHa : StronglyAdapted 𝓕 H :=
    fun t => (comp_stronglyAdapted 𝓕 hg hX t).mul ((hσ t).pow 2)
  have hHp : IsStronglyPredictable 𝓕 H :=
    (comp_stronglyPredictable 𝓕 hg hX hcont).mul
      ((hσ.isStronglyPredictable_of_leftContinuous hσl).pow 2)
  have hKb : 0 ≤ K * C ^ 2 := mul_nonneg hK (sq_nonneg C)
  have hHb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K * C ^ 2 := by
    intro t ht ω
    have hsq : |σ t ω| ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hσb t ht ω) 2
    simpa only [H, abs_mul, abs_pow] using
      mul_le_mul (hgb _ (hcompact t ω)) hsq (sq_nonneg _) hK
  have hpoint : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun k => leftStep (p k) H z.1 z.2) atTop (𝓝 (H z.1 z.2)) := by
    have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht, hweightedAvoid] with z hz ha
    have hσZ := leftStep_tendsto p σ hσl hmesh hδ hz z.2
    have hmul : Tendsto (fun k =>
        leftStep (p k) (fun t ω => g (X t ω)) z.1 z.2 *
          (leftStep (p k) σ z.1 z.2) ^ 2) atTop (𝓝 (H z.1 z.2)) := by
      by_cases hv : (σ z.1 z.2) ^ 2 = 0
      · have hs : Tendsto (fun k => K * (leftStep (p k) σ z.1 z.2) ^ 2) atTop (𝓝 0) := by
          simpa only [hv, mul_zero] using (hσZ.pow 2).const_mul K
        have hbnd (k : ℕ) :
            ‖leftStep (p k) (fun t ω => g (X t ω)) z.1 z.2 *
              (leftStep (p k) σ z.1 z.2) ^ 2‖ ≤
              K * (leftStep (p k) σ z.1 z.2) ^ 2 := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (leftStep (p k) σ z.1 z.2))]
          exact mul_le_mul_of_nonneg_right
            (leftStep_abs_le (p k) _ hK (fun t _ ω => hgb _ (hcompact t ω)) z.1 z.2)
            (sq_nonneg _)
        simpa only [H, hv, mul_zero] using squeeze_zero_norm hbnd hs
      · exact (leftStep_comp_tendsto p hmesh hδ hcont hz z.2
          (hgc _ (hcompact z.1 z.2) (ha hv))).mul (hσZ.pow 2)
    convert hmul using 1
    funext k
    obtain ⟨i, hi⟩ := (p k).exists_cell hz
    simp only [leftStep_eq_of_mem (p k) H hi, leftStep_eq_of_mem (p k) _ hi]
    rfl
  have hsq := bounded_square_error_tendsto p 𝓕 hHa hHp hKb hHb hpoint
  have hW := bounded_memLp (μ := μ) 𝓕 H hHp hHb
  have hU (k : ℕ) := leftStep_memLp (μ := μ) (p k) 𝓕 H hHa hKb hHb
  have hb (k : ℕ) := drift_error_le (hU k) hW
  simp only [Function.uncurry_def, integral_leftStep, H] at hb
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hb
  simpa only [mul_zero] using hsq.const_mul (T : ℝ)

include hcont hcompact hg hX hK hgb in
/-- The limiting variance integrand has genuine product L², independently
of any convergence or exceptional-set assertion. -/
theorem variance_product_memLp
    (σ : ℝ≥0 → Ω → ℝ) (hσ : IsStronglyPredictable 𝓕 σ) {C : ℝ}
    (hσb : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    MemLp (fun z : ℝ≥0 × Ω => g (X z.1 z.2) * (σ z.1 z.2) ^ 2)
      2 ((timeMeasure_T T).prod μ) := by
  have hσsq : IsStronglyPredictable 𝓕 (fun t ω => (σ t ω) ^ 2) := by
    unfold IsStronglyPredictable at hσ ⊢
    exact hσ.pow 2
  apply ItoProductApproximation.product_memLp T 𝓕 _ (fun t ω => (σ t ω) ^ 2)
    (comp_stronglyPredictable 𝓕 hg hX hcont) hσsq hK
    (fun t _ ω => hgb _ (hcompact t ω))
  intro t ht ω
  simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hσb t ht ω) 2

include hcompact hg hX hK hgb in
/-- Every actual finite variance quadrature sum is square integrable before
taking a limit. Adaptedness and bounds suffice for this finite statement. -/
theorem variance_quadrature_memLp {n : ℕ} (q : Partition T n)
    (σ : ℝ≥0 → Ω → ℝ) (hσ : StronglyAdapted 𝓕 σ) {C : ℝ}
    (hσb : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C) :
    MemLp (fun ω => ∑ i : Fin n,
      (g (X (q.time i.castSucc) ω) * (σ (q.time i.castSucc) ω) ^ 2) *
        ((q.time i.succ : ℝ) - q.time i.castSucc)) 2 μ := by
  let H := fun t ω => g (X t ω) * (σ t ω) ^ 2
  have hHa : StronglyAdapted 𝓕 H :=
    fun t => (comp_stronglyAdapted 𝓕 hg hX t).mul ((hσ t).pow 2)
  have hHb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ K * C ^ 2 := by
    intro t ht ω
    simpa only [H, abs_mul, abs_pow] using
      mul_le_mul (hgb _ (hcompact t ω))
        (pow_le_pow_left₀ (abs_nonneg _) (hσb t ht ω) 2) (sq_nonneg _) hK
  have hU := leftStep_memLp (μ := μ) q 𝓕 H hHa (mul_nonneg hK (sq_nonneg C)) hHb
  have hm := (SolutionDifferenceEnergy.drift_integral_moments T hU).1
  simpa only [Function.uncurry_def, integral_leftStep, H] using hm

include hmesh hδ hcont hcompact hgc hg hX hK hgb in
/-- The same literal quadrature converges in measure, with genuine source
and target L² membership supplied by the preceding finite estimates. -/
theorem variance_quadrature_tendstoInMeasure
    (σ : ℝ≥0 → Ω → ℝ) (hσ : StronglyAdapted 𝓕 σ)
    (hσl : ∀ ω, IsLeftContinuous (fun t => σ t ω)) {C : ℝ}
    (hσb : ∀ t ∈ Icc 0 T, ∀ ω, |σ t ω| ≤ C)
    (hweightedAvoid : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      (σ z.1 z.2) ^ 2 ≠ 0 → X z.1 z.2 ∉ S) :
    TendstoInMeasure μ (fun k ω =>
      ∑ i : Fin (m k), (g (X ((p k).time i.castSucc) ω) *
        (σ ((p k).time i.castSucc) ω) ^ 2) *
          (((p k).time i.succ : ℝ) - (p k).time i.castSucc)) atTop
      (fun ω => ∫ t, g (X t ω) * (σ t ω) ^ 2 ∂timeMeasure_T T) := by
  apply ItoProductApproximation.tendstoInMeasure_of_mean_square
  · intro k
    exact variance_quadrature_memLp hcompact 𝓕 hg hX hK hgb (p k) σ hσ hσb
  · exact (SolutionDifferenceEnergy.drift_integral_moments T
      (variance_product_memLp hcont hcompact 𝓕 hg hX hK hgb σ
        (hσ.isStronglyPredictable_of_leftContinuous hσl) hσb)).1
  · exact variance_quadrature_square_error_tendsto p hmesh hδ hcont hcompact hgc
      𝓕 hg hX hK hgb σ hσ hσl hσb hweightedAvoid

end Drift

end ItoPort.ExceptionalQuadrature
