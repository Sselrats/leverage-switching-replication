import ItoPort.C11Steklov
import ItoPort.CompactItoFormula
import ItoPort.AugmentedStoppedIntegrand

/-!
# Compact-state Itô formula for genuinely C¹,¹ biases

The actual C² Itô formula is applied to explicit Steklov averages. Ordinary
product-measure L² convergence controls the actual raw Itô classes. A weighted
Lebesgue-null occupation property transfers the genuine a.e. second derivative
limit, including stopped paths whose diffusion is zero after exit. The final
statement takes a bounded SDE equation, not an Itô formula for the target bias.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ItoPort.C11CompactIto
open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
  MathFin.ItoIntegralProcessLocalMartingaleGeneral
open ItoPartitionApproximation
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Actual raw-class energy is computed in the ordinary product measure. -/
theorem raw_norm_sub_sq (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {f g : ℝ≥0 × Ω → ℝ} (hφ : ⇑φ =ᵐ[(timeMeasure_T T).prod μ] f)
    (hψ : ⇑ψ =ᵐ[(timeMeasure_T T).prod μ] g) :
    ‖φ - ψ‖ ^ 2 = ∫ z, (f z - g z) ^ 2 ∂(timeMeasure_T T).prod μ := by
  have hm : @StronglyMeasurable _ ℝ _ (natFiltration hBmeas).predictable
      (fun z => ((φ - ψ) z) ^ 2) :=
    (Lp.stronglyMeasurable (φ - ψ)).pow 2
  rw [lp_two_norm_sq]
  change (∫ z, ((φ - ψ) z) ^ 2 ∂((timeMeasure_T T).prod μ).trim
    (natFiltration hBmeas).predictable_le_prod) = _
  rw [← integral_trim (natFiltration hBmeas).predictable_le_prod hm]
  apply integral_congr_ae
  filter_upwards [ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod (Lp.coeFn_sub φ ψ),
    hφ, hψ] with z hz hφz hψz
  rw [hz, Pi.sub_apply, hφz, hψz]

/-- Bounded ordinary product-a.e. coefficient convergence implies convergence
of the genuine raw L² classes. No representative is evaluated at random times. -/
theorem tendsto_raw_of_bounded_coefficients (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : ℕ → Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    (ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {f : ℕ → ℝ≥0 × Ω → ℝ} {g : ℝ≥0 × Ω → ℝ} {C : ℝ}
    (hφ : ∀ n, ⇑(φ n) =ᵐ[(timeMeasure_T T).prod μ] f n)
    (hψ : ⇑ψ =ᵐ[(timeMeasure_T T).prod μ] g)
    (hfbound : ∀ n, ∀ᵐ z ∂(timeMeasure_T T).prod μ, |f n z| ≤ C)
    (hgbound : ∀ᵐ z ∂(timeMeasure_T T).prod μ, |g z| ≤ C)
    (hlim : ∀ᵐ z ∂(timeMeasure_T T).prod μ, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto φ atTop (𝓝 ψ) := by
  have hfm n := (AugmentedStoppedIntegrand.rawLp_memLp_prod T hBmeas (φ n)).aestronglyMeasurable.congr (hφ n)
  have hgm := (AugmentedStoppedIntegrand.rawLp_memLp_prod T hBmeas ψ).aestronglyMeasurable.congr hψ
  have hb n : ∀ᵐ z ∂(timeMeasure_T T).prod μ, ‖(f n z - g z) ^ 2‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [hfbound n, hgbound] with z hz hg
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hh : |f n z - g z| ≤ 2 * C := (abs_sub _ _).trans (by linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hp : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun n => (f n z - g z) ^ 2) atTop (𝓝 0) := by
    filter_upwards [hlim] with z hz
    simpa using (hz.sub (tendsto_const_nhds (x := g z))).pow 2
  have hs : Tendsto (fun n => ∫ z, (f n z - g z) ^ 2 ∂(timeMeasure_T T).prod μ) atTop (𝓝 0) := by
    simpa only [integral_zero, Pi.pow_apply, Pi.sub_apply] using tendsto_integral_of_dominated_convergence
      (fun _ => (2 * C) ^ 2) (fun n => ((hfm n).sub hgm).pow 2) (integrable_const _) hb hp
  have hn : Tendsto (fun n => ‖φ n - ψ‖ ^ 2) atTop (𝓝 0) := by
    simpa only [raw_norm_sub_sq T hBmeas _ _ (hφ _) hψ] using hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hn

omit [IsProbabilityMeasure μ] in
/-- A compact state-space a.e. assertion transfers only where the diffusion
is nonzero. This retains the post-exit stopped boundary correctly. -/
theorem transfer_compact_property {T : ℝ≥0} {a b : ℝ}
    {X σ : ℝ≥0 → Ω → ℝ} (hcompact : ∀ t ω, X t ω ∈ Icc a b)
    (hnull : ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ z ∂(timeMeasure_T T).prod μ, σ z.1 z.2 ≠ 0 → X z.1 z.2 ∉ N)
    {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume.restrict (Icc a b), p y) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, σ z.1 z.2 ≠ 0 → p (X z.1 z.2) := by
  have hp' : ∀ᵐ y ∂volume, y ∈ Icc a b → p y :=
    (ae_restrict_iff' measurableSet_Icc).mp hp
  have hz : volume {y | y ∈ Icc a b ∧ ¬p y} = 0 := by
    simpa only [ae_iff, not_imp] using hp'
  filter_upwards [hnull _ hz] with z hz hσ
  by_contra h
  exact hz hσ ⟨hcompact _ _, h⟩

/-- Actual generalized Itô on a positive compact state range. The only
occupation input concerns arbitrary Lebesgue-null sets while σ is nonzero;
it is independently derived for the actual CIR process. -/
theorem terminal_formula
    (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous (fun t => B t ω))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ioi 0))
    (hlip : LocallyLipschitzOn (Ioi 0) (deriv f))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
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
        itoContinuousMod T hBmeas (coefficientClass T hBmeas σ hσ hσleft hσbound) t ω)
    (hnull : ∀ N : Set ℝ, volume N = 0 →
      ∀ᵐ z ∂(timeMeasure_T T).prod μ, σ z.1 z.2 ≠ 0 → X z.1 z.2 ∉ N) :
    ∃ ψ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
      ⇑ψ =ᵐ[(timeMeasure_T T).prod μ] (fun z => deriv f (X z.1 z.2) * σ z.1 z.2) ∧
      ∀ᵐ ω ∂μ, f (X T ω) = f (X 0 ω) +
        (∫ s, deriv f (X s ω) * β s ω +
          (1 / 2 : ℝ) * deriv (deriv f) (X s ω) * σ s ω ^ 2 ∂timeMeasure_T T) +
        itoContinuousMod T hBmeas ψ T ω := by
  let 𝓕 := augFiltration (μ := μ) hBmeas
  have hpos t ω : 0 < X t ω := ha.trans_le (hcompact t ω).1
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun y hy => ha.trans_le hy.1
  obtain ⟨C, hC, hCb⟩ := C11Steklov.exists_uniform_bound hf hlip ha b
  have hf'b y (hy : y ∈ Icc a b) : |deriv f y| ≤ C := by
    exact le_of_tendsto ((C11Steklov.approx_deriv_tendsto hf (hsub hy)).abs)
      (Eventually.of_forall fun n => (hCb n y hy).2.1)
  let fn := C11Steklov.approx f
  choose ψn hψn hformula using fun n => CompactItoFormula.terminal_formula hB T hBmeas hBcont
    isOpen_Ioi (C11Steklov.approx_C2 hf n) hsub X β σ x₀ hX hXcont hcompact
    hβ hβleft hσ hσleft hKβ hKσ hβbound hσbound heq
  let H : ℝ≥0 → Ω → ℝ := fun t ω => deriv f (X t ω)
  have hH := CompactItoFormula.compact_comp_stronglyAdapted 𝓕
    ((hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub) hX hcompact
  have hHcont := CompactItoFormula.compact_comp_continuous
    ((hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hsub) hXcont hcompact
  have hHl : ∀ ω, IsLeftContinuous (fun t => H t ω) :=
    fun ω t => (hHcont ω).continuousAt.continuousWithinAt
  have hHp := hH.isStronglyPredictable_of_leftContinuous hHl
  have hσp := hσ.isStronglyPredictable_of_leftContinuous hσleft
  have hHb : ∀ t ∈ Icc 0 T, ∀ ω, |H t ω| ≤ C := fun t _ ω => hf'b _ (hcompact t ω)
  let ψ := ItoProductApproximation.productClass T hBmeas H σ hHp hσp hC hHb hσbound
  have hψ := ItoProductApproximation.productClass_ae_eq T hBmeas H σ hHp hσp hC hHb hσbound
  have ht : ∀ᵐ z ∂(timeMeasure_T T).prod μ, z.1 ∈ Ioc (0 : ℝ≥0) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hclasses : Tendsto ψn atTop (𝓝 ψ) := by
    apply tendsto_raw_of_bounded_coefficients T hBmeas ψn ψ hψn hψ
      (C := C * Kσ)
    · intro n
      filter_upwards [ht] with z hz
      rw [abs_mul]
      exact mul_le_mul (hCb n _ (hcompact z.1 z.2)).2.1
        (hσbound z.1 ⟨hz.1.le, hz.2⟩ z.2) (abs_nonneg _) hC
    · filter_upwards [ht] with z hz
      rw [abs_mul]
      exact mul_le_mul (hf'b _ (hcompact z.1 z.2))
        (hσbound z.1 ⟨hz.1.le, hz.2⟩ z.2) (abs_nonneg _) hC
    · exact ae_of_all _ (fun z =>
        (C11Steklov.approx_deriv_tendsto hf (hpos z.1 z.2)).mul_const _)
  have hIto : TendstoInMeasure μ (fun n => itoContinuousMod T hBmeas (ψn n) T) atTop
      (itoContinuousMod T hBmeas ψ T) := by
    have hm (v : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
        itoContinuousMod T hBmeas v T =ᵐ[μ] ⇑(itoIntegralCLM_T hB T hBmeas v) := by
      simpa only [itoProcessCLM_terminal_eq] using
        itoContinuousMod_modification hB T hBmeas hBcont v (le_refl T)
    exact (tendstoInMeasure_of_tendsto_Lp
      (((itoIntegralCLM_T hB T hBmeas).continuous.tendsto ψ).comp hclasses)).congr
        (fun n => (hm (ψn n)).symm) (hm ψ).symm
  let G : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ := fun v t ω =>
    deriv v (X t ω) * β t ω + (1 / 2 : ℝ) * deriv (deriv v) (X t ω) * σ t ω ^ 2
  have hsecond := transfer_compact_property hcompact hnull
    (C11Steklov.approx_second_deriv_tendsto_ae hf hlip ha hab)
  have hGlim : ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      Tendsto (fun n => G (fn n) z.1 z.2) atTop (𝓝 (G f z.1 z.2)) := by
    filter_upwards [hsecond] with z hz
    have hfirst := (C11Steklov.approx_deriv_tendsto hf (hpos z.1 z.2)).mul_const (β z.1 z.2)
    by_cases hs : σ z.1 z.2 = 0
    · simpa only [G, hs, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] using hfirst
    · exact hfirst.add (((hz hs).const_mul (1 / 2 : ℝ)).mul_const _)
  have hswap : ∀ᵐ z ∂μ.prod (timeMeasure_T T),
      Tendsto (fun n => G (fn n) z.2 z.1) atTop (𝓝 (G f z.2 z.1)) := by
    apply ae_of_ae_map (μ := μ.prod (timeMeasure_T T))
      (p := fun z : ℝ≥0 × Ω => Tendsto (fun n => G (fn n) z.1 z.2) atTop (𝓝 (G f z.1 z.2)))
      measurable_swap.aemeasurable
    simpa only [Measure.prod_swap] using hGlim
  have hGint : ∀ᵐ ω ∂μ,
      Tendsto (fun n => ∫ s, G (fn n) s ω ∂timeMeasure_T T) atTop
        (𝓝 (∫ s, G f s ω ∂timeMeasure_T T)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
    have hbmeas := CompactItoFormula.predictable_time_measurable 𝓕
      (hβ.isStronglyPredictable_of_leftContinuous hβleft) ω
    have hsmeas := CompactItoFormula.predictable_time_measurable 𝓕 hσp ω
    apply tendsto_integral_of_dominated_convergence (fun _ => C * Kβ + (1 / 2 : ℝ) * C * Kσ ^ 2)
    · intro n
      have hm : Measurable (fun t => G (fn n) t ω) :=
        (((measurable_deriv (fn n)).comp (hXcont ω).measurable).mul hbmeas).add
          ((measurable_const.mul
            ((measurable_deriv (deriv (fn n))).comp (hXcont ω).measurable)).mul
              (hsmeas.pow_const 2))
      exact hm.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hv := hCb n _ (hcompact t ω)
      have hb := hβbound t ⟨ht.1.le, ht.2⟩ ω
      have hs := hσbound t ⟨ht.1.le, ht.2⟩ ω
      change |G (fn n) t ω| ≤ _
      apply (abs_add_le _ _).trans
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (σ t ω))]
      apply add_le_add
      · exact mul_le_mul hv.2.1 hb (abs_nonneg _) hC
      · have hs2 : σ t ω ^ 2 ≤ Kσ ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv.2.2 (by norm_num)) hs2
          (sq_nonneg _) (by positivity)
    · exact hω
  obtain ⟨subseq, hsubseq, hnoise⟩ := hIto.exists_seq_tendsto_ae
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [ae_all_iff.mpr hformula, hGint, hnoise] with ω hform hGω hnoiseω
  have hv := (C11Steklov.approx_tendsto hf.continuousOn (hpos T ω)).comp hsubseq.tendsto_atTop
  have h0 := (C11Steklov.approx_tendsto hf.continuousOn (hpos 0 ω)).comp hsubseq.tendsto_atTop
  have hr := (h0.add (hGω.comp hsubseq.tendsto_atTop)).add hnoiseω
  have he : (fun n => fn (subseq n) (X T ω)) =
      fun n => fn (subseq n) (X 0 ω) + (∫ s, G (fn (subseq n)) s ω ∂timeMeasure_T T) +
        itoContinuousMod T hBmeas (ψn (subseq n)) T ω := by
    funext n
    simpa only [fn, G, iteratedDeriv_succ, iteratedDeriv_zero] using hform (subseq n)
  exact tendsto_nhds_unique (he ▸ hv) hr

end ItoPort.C11CompactIto
