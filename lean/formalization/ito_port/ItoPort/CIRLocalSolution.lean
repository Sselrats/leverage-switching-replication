/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
The drift all-time realization proof below adapts DriftProcessModification.lean.
Modified for Lean 4.34 compatibility, 2026-10-01. See THIRD_PARTY.json.
-/
import MathFin.Foundations.SDEPathwise
import ItoPort.CIRLocalCoefficients

/-!
# Actual small-horizon solutions from the predictable L² Picard fixed point

The process constructed here starts at a deterministic constant. Its natural-filtration
adaptedness, almost-sure continuous paths, and integral equation on one common event
are derived from the actual Picard fixed point. The time horizon must satisfy the
Picard contraction bound. No all-horizon existence, exit-time consistency, positivity,
or untruncated CIR solution is asserted.
-/

noncomputable section

namespace ItoPort.CIRLocalSolution

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM MathFin.ItoIntegralProcess
  MathFin.ItoIntegralProcessGeneral MathFin.ItoIntegralProcessContinuousModification
  MathFin.SDEExistence
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

/-- The Lebesgue drift realization holds simultaneously at all times in the horizon.
The good event and the energy subsequence are selected before the time argument. -/
theorem drift_eq_setIntegral_all (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (g : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → driftContinuousMod T hBmeas g t ω
      = ∫ s in Set.Ioc (0 : ℝ≥0) t, ⇑g (s, ω) ∂timeMeasure := by
  set V := (approxSeq T hBmeas g).choose with hVdef
  have hV := (approxSeq T hBmeas g).choose_spec
  have hg_prod : MemLp (⇑g) 2 ((timeMeasure_T T).prod μ) := by
    apply memLp_two_iff_integrable_sq
      (aestronglyMeasurable_of_aestronglyMeasurable_trim
        (natFiltration hBmeas).predictable_le_prod (Lp.aestronglyMeasurable g)) |>.mpr
    exact integrable_of_integrable_trim
      (natFiltration hBmeas).predictable_le_prod (Lp.memLp g).integrable_sq
  have hg_slice : ∀ᵐ ω ∂μ, MemLp (fun s ↦ ⇑g (s, ω)) 2 (timeMeasure_T T) := by
    filter_upwards [hg_prod.aestronglyMeasurable.prodMk_right, hg_prod.integrable_sq.prod_left_ae] with ω hω1 hω2
    exact (memLp_two_iff_integrable_sq hω1).mpr hω2
  -- the ω-slice energy and its L¹(μ) decay
  set D : ℕ → Ω → ℝ := fun n ω ↦
    ∫ s in Set.Ioc (0 : ℝ≥0) T, (⇑(V n).val s ω - ⇑g (s, ω)) ^ 2 ∂timeMeasure with hDdef
  have hDnn : ∀ n, 0 ≤ᵐ[μ] D n := fun n ↦ ae_of_all _ fun ω ↦ integral_nonneg fun s ↦ sq_nonneg _
  have hDint : ∀ n, Integrable (D n) μ :=
    fun n ↦ (drift_slice_sq_integrable T hBmeas g (V n)).integral_prod_right
  have hD0 : Tendsto (fun n ↦ ∫ ω, D n ω ∂μ) atTop (𝓝 0) := by
    have heq : ∀ n, (∫ ω, D n ω ∂μ) = ‖simpleAssembly_T (μ := μ) T hBmeas (V n) - g‖ ^ 2 :=
      fun n ↦ drift_slice_energy_eq T hBmeas g (V n)
    simp_rw [heq]
    have h0 : Tendsto (fun n ↦ ‖simpleAssembly_T (μ := μ) T hBmeas (V n) - g‖) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ norm_nonneg _) hV
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    simpa using h0.pow 2
  -- L¹ decay ⟹ convergence in measure ⟹ a.e.-convergent subsequence
  have hDeLp : Tendsto (fun n ↦ eLpNorm (D n - fun _ ↦ (0 : ℝ)) 1 μ) atTop (𝓝 0) := by
    have hrw : ∀ n, eLpNorm (D n - fun _ ↦ (0 : ℝ)) 1 μ = ENNReal.ofReal (∫ ω, D n ω ∂μ) := by
      intro n
      have hsub : (D n - fun _ ↦ (0 : ℝ)) = D n := by funext ω; simp
      have hlint : (∫⁻ ω, ‖D n ω‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (D n ω) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hDnn n] with ω hω
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hω]
      rw [hsub, eLpNorm_one_eq_lintegral_enorm (hDint n).aestronglyMeasurable, hlint,
        ← ofReal_integral_eq_lintegral_ofReal (hDint n) (hDnn n)]
    rw [tendsto_congr hrw, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hD0
  have hDmeasure : TendstoInMeasure μ D atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hDeLp
  obtain ⟨ns, hns_mono, hns_ae⟩ := hDmeasure.exists_seq_tendsto_ae
  -- combine, a.e. ω
  filter_upwards [hns_ae, hg_slice, driftContinuousMod_tendsto T hBmeas g] with ω hωD hωg hωlim
  intro t ht
  have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hlim_sub : Tendsto (fun k ↦ driftSimpleProcess hBmeas (V (ns k)).val t ω) atTop
      (𝓝 (driftContinuousMod T hBmeas g t ω)) := (hωlim t ht).comp hns_mono.tendsto_atTop
  have hlim_int : Tendsto (fun k ↦ driftSimpleProcess hBmeas (V (ns k)).val t ω) atTop
      (𝓝 (∫ s in Set.Ioc (0 : ℝ≥0) t, ⇑g (s, ω) ∂timeMeasure)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_)
      (g := fun k ↦ Real.sqrt ((T : ℝ) * D (ns k) ω)) ?_
    · -- dist bound via interval Cauchy–Schwarz
      have hVt : MemLp (fun s ↦ ⇑(V (ns k)).val s ω) 2 (timeMeasure.restrict (Set.Ioc 0 t)) :=
        (memLp_slice T hBmeas (V (ns k)).val ω).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
      have hgt : MemLp (fun s ↦ ⇑g (s, ω)) 2 (timeMeasure.restrict (Set.Ioc 0 t)) :=
        hωg.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl)
      have hfT : MemLp (fun s ↦ ⇑(V (ns k)).val s ω - ⇑g (s, ω)) 2
          (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
        (memLp_slice T hBmeas (V (ns k)).val ω).sub hωg
      rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rw [driftSimpleProcess_eq_setIntegral,
        ← integral_sub (hVt.integrable (by norm_num)) (hgt.integrable (by norm_num))]
      calc (∫ s in Set.Ioc (0 : ℝ≥0) t, (⇑(V (ns k)).val s ω - ⇑g (s, ω)) ∂timeMeasure) ^ 2
          ≤ (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)).real Set.univ
              * ∫ s in Set.Ioc (0 : ℝ≥0) t, (⇑(V (ns k)).val s ω - ⇑g (s, ω)) ^ 2 ∂timeMeasure :=
            sq_integral_le_measureReal_mul (hVt.sub hgt)
        _ ≤ (T : ℝ) * D (ns k) ω := by
            rw [measureReal_def, Measure.restrict_apply_univ, timeMeasure_Ioc,
              ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact t.coe_nonneg),
              NNReal.coe_zero, sub_zero]
            refine mul_le_mul (by exact_mod_cast ht) ?_ (integral_nonneg fun s ↦ sq_nonneg _)
              T.coe_nonneg
            exact setIntegral_mono_set hfT.integrable_sq (ae_of_all _ fun s ↦ sq_nonneg _)
              (Set.Ioc_subset_Ioc_right ht).eventuallyLE
    · rw [← Real.sqrt_zero, ← mul_zero (T : ℝ)]
      exact (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.mul hωD)
  exact tendsto_nhds_unique hlim_sub hlim_int

/-- Uniform drift approximation supplies continuous paths on the full horizon. -/
theorem drift_continuousOn (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun t => driftContinuousMod T hBmeas φ t ω) (Icc 0 T) := by
  set V := (approxSeq T hBmeas φ).choose with hVdef
  have hV := (approxSeq T hBmeas φ).choose_spec
  have hstep_bound (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) (a : ℕ) :
      ‖driftSimpleProcess hBmeas (V a).val t ω -
        driftSimpleProcess hBmeas (V (a + 1)).val t ω‖ ≤
      ⨆ j : Iic T, |driftSimpleProcess hBmeas (V a - V (a + 1)).val j ω| := by
    have hcoe : ((V a - V (a + 1)).val : SimpleProcess ℝ (natFiltration hBmeas))
        = (V a).val - (V (a + 1)).val := rfl
    rw [show driftSimpleProcess hBmeas (V a).val t ω -
        driftSimpleProcess hBmeas (V (a + 1)).val t ω =
        driftSimpleProcess hBmeas (V a - V (a + 1)).val t ω from by
      rw [hcoe]
      exact (congrFun (driftSimpleProcess_sub hBmeas (V a).val (V (a + 1)).val t) ω).symm,
      Real.norm_eq_abs]
    exact drift_norm_le_iSup_Iic hBmeas (V a - V (a + 1)).val ω ht
  filter_upwards [drift_ae_eventually_sup_lt T hBmeas φ V hV,
    driftContinuousMod_tendsto T hBmeas φ] with ω hω htends
  rw [show (Icc 0 T : Set ℝ≥0) = Iic T from by ext x; simp]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hω
  have huniform : TendstoUniformlyOn (fun n t => driftSimpleProcess hBmeas (V n).val t ω)
      (fun t => driftContinuousMod T hBmeas φ t ω) atTop (Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend0 : Tendsto (fun n => 4 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 4 * 0 from by ring]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 4
    filter_upwards [eventually_ge_atTop N, htend0.eventually_lt_const hε] with n hn hnε
    intro t ht
    rw [dist_comm]
    have htendsto : Tendsto (fun k => driftSimpleProcess hBmeas (V (k + n)).val t ω) atTop
        (𝓝 (driftContinuousMod T hBmeas φ t ω)) :=
      (htends t ht).comp (tendsto_add_atTop_nat n)
    have hstep : ∀ k, dist (driftSimpleProcess hBmeas (V (k + n)).val t ω)
        (driftSimpleProcess hBmeas (V (k + 1 + n)).val t ω) ≤
        (3 / 4 : ℝ) ^ n * (3 / 4 : ℝ) ^ k := by
      intro k
      rw [show k + 1 + n = (k + n) + 1 from by ring, dist_eq_norm]
      refine (hstep_bound ω t ht (k + n)).trans ?_
      exact (hN (k + n) (hn.trans (Nat.le_add_left n k))).le.trans
        (le_of_eq (by rw [pow_add]; ring))
    have h0 := dist_le_of_le_geometric_of_tendsto₀ (3 / 4)
      ((3 / 4 : ℝ) ^ n) (by norm_num) hstep htendsto
    simp only [zero_add] at h0
    refine lt_of_le_of_lt (h0.trans (le_of_eq ?_)) hnε
    rw [show (1 : ℝ) - 3 / 4 = 1 / 4 from by norm_num]
    ring
  exact huniform.continuousOn (Eventually.of_forall (fun n =>
    (driftSimpleProcess_continuous hBmeas (V n).val ω).continuousOn)).frequently

/-- Centered Lipschitz composition is the literal coefficient composition almost everywhere. -/
theorem lipComp_coeFn (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (X : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) :
    ⇑(lipComp T hBmeas f L hf X) =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
      fun z => f (X z) := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 _ (f 0))
      ((lipschitz_sub_const hf).compLp (by simp) X),
    Lp.coeFn_const 2 (trimMeasure_T (μ := μ) T hBmeas) (f 0),
    (lipschitz_sub_const hf).coeFn_compLp (by simp) X] with z hz hc hfz
  change (↑(Lp.const 2 (trimMeasure_T (μ := μ) T hBmeas) (f 0) +
    (lipschitz_sub_const hf).compLp (by simp) X) : (ℝ≥0 × Ω) → ℝ) z = _
  rw [hz]
  simp only [Pi.add_apply, hfz, hc, Function.comp_apply, Function.const_apply]
  ring

/-- The chosen drift limit vanishes at time zero for every sample. -/
@[simp] theorem drift_zero (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) (ω : Ω) :
    driftContinuousMod T hBmeas φ 0 ω = 0 := by
  unfold driftContinuousMod
  simp_rw [driftSimpleProcess_eq_setIntegral, Ioc_self, Measure.restrict_empty, integral_zero_measure]
  exact tendsto_const_nhds.limUnder_eq

/-- The chosen Itô limit also vanishes at zero for every sample. -/
@[simp] theorem ito_zero (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas)) (ω : Ω) :
    itoContinuousMod T hBmeas φ 0 ω = 0 := by
  unfold itoContinuousMod
  simp_rw [itoSimpleProcess_zero_time]
  exact tendsto_const_nhds.limUnder_eq

/-- Each drift time slice is integrable, derived from the actual spacetime L² input. -/
theorem drift_integrable (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas))
    {t : ℝ≥0} (ht : t ≤ T) : Integrable (driftContinuousMod T hBmeas φ t) μ := by
  have hp : Integrable (⇑φ) ((timeMeasure_T T).prod μ) :=
    integrable_of_integrable_trim (natFiltration hBmeas).predictable_le_prod
      ((Lp.memLp φ).integrable (by norm_num))
  have hp' : Integrable (⇑φ) ((timeMeasure_T t).prod μ) :=
    hp.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl)
  apply hp'.integral_prod_right.congr
  filter_upwards [drift_eq_setIntegral_all T hBmeas φ] with ω hω
  exact (hω t ht).symm

section Picard

variable (hB : IsPreBrownianReal B μ) (T : ℝ≥0)
  (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
  {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
  (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ)
  (hc : (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1)

/-- The genuine Banach fixed point with a deterministic constant initial value. -/
def fixedPoint : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  picardSolution hB T hBmeas hBcont hb hσ (Lp.const 2 _ x₀) hc

/-- The drift coefficient applied to the fixed point, as a predictable L² class. -/
def driftClass : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  lipComp T hBmeas b Lb hb (fixedPoint hB T hBmeas hBcont hb hσ x₀ hc)

/-- The diffusion coefficient applied to the same fixed point. -/
def diffusionClass : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas) :=
  lipComp T hBmeas σ Lσ hσ (fixedPoint hB T hBmeas hBcont hb hσ x₀ hc)

/-- A pointwise-defined process built from the actual drift and Itô representatives. -/
def process (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ + driftContinuousMod T hBmeas (driftClass hB T hBmeas hBcont hb hσ x₀ hc) t ω
    + itoContinuousMod T hBmeas (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) t ω

@[simp] theorem process_zero (ω : Ω) :
    process hB T hBmeas hBcont hb hσ x₀ hc 0 ω = x₀ := by
  simp [process]

/-- The actual process represents the fixed point in predictable spacetime L². -/
theorem fixedPoint_ae_process :
    ⇑(fixedPoint hB T hBmeas hBcont hb hσ x₀ hc)
      =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
    Function.uncurry (process hB T hBmeas hBcont hb hσ x₀ hc) := by
  filter_upwards [sde_pathwise_decomposition hB T hBmeas hBcont hb hσ
    (Lp.const 2 _ x₀) hc, Lp.coeFn_const 2 (trimMeasure_T (μ := μ) T hBmeas) x₀]
    with z hz hc₀
  simpa only [fixedPoint, process, driftClass, diffusionClass, Function.uncurry, hc₀,
    Function.const_apply] using hz

/-- The constructed process is genuinely predictable, including on exceptional samples. -/
theorem process_stronglyPredictable :
    IsStronglyPredictable (natFiltration hBmeas)
      (process hB T hBmeas hBcont hb hσ x₀ hc) := by
  exact (stronglyMeasurable_const.add
    (driftContinuousMod_isStronglyPredictable T hBmeas
      (driftClass hB T hBmeas hBcont hb hσ x₀ hc))).add
    (itoContinuousMod_isStronglyPredictable hB T hBmeas hBcont
      (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc))

theorem process_stronglyAdapted :
    StronglyAdapted (natFiltration hBmeas)
      (process hB T hBmeas hBcont hb hσ x₀ hc) :=
  (process_stronglyPredictable hB T hBmeas hBcont hb hσ x₀ hc).stronglyAdapted

/-- Continuity is proved on one common full-measure event over the whole horizon. -/
theorem process_continuousOn : ∀ᵐ ω ∂μ,
    ContinuousOn (fun t => process hB T hBmeas hBcont hb hσ x₀ hc t ω) (Icc 0 T) := by
  filter_upwards [drift_continuousOn T hBmeas
      (driftClass hB T hBmeas hBcont hb hσ x₀ hc),
    itoContinuousMod_continuousOn hB T hBmeas hBcont
      (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc)] with ω hd hi
  exact (continuousOn_const.add hd).add hi

theorem process_memLp : MemLp
    (Function.uncurry (process hB T hBmeas hBcont hb hσ x₀ hc)) 2
      (trimMeasure_T (μ := μ) T hBmeas) :=
  (Lp.memLp _).ae_eq (fixedPoint_ae_process hB T hBmeas hBcont hb hσ x₀ hc)

/-- The drift integrand class really is the coefficient evaluated at the constructed process. -/
theorem driftClass_ae :
    ⇑(driftClass hB T hBmeas hBcont hb hσ x₀ hc)
      =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
    fun z => b (process hB T hBmeas hBcont hb hσ x₀ hc z.1 z.2) := by
  filter_upwards [lipComp_coeFn T hBmeas hb
      (fixedPoint hB T hBmeas hBcont hb hσ x₀ hc),
    fixedPoint_ae_process hB T hBmeas hBcont hb hσ x₀ hc] with z hd hz
  exact hd.trans (congrArg b hz)

/-- The diffusion integrand class is likewise the literal coefficient composition. -/
theorem diffusionClass_ae :
    ⇑(diffusionClass hB T hBmeas hBcont hb hσ x₀ hc)
      =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
    fun z => σ (process hB T hBmeas hBcont hb hσ x₀ hc z.1 z.2) := by
  filter_upwards [lipComp_coeFn T hBmeas hσ
      (fixedPoint hB T hBmeas hBcont hb hσ x₀ hc),
    fixedPoint_ae_process hB T hBmeas hBcont hb hσ x₀ hc] with z hd hz
  exact hd.trans (congrArg σ hz)

/-- On one common event, all horizon times satisfy the actual stochastic integral equation.
The Itô term uses the continuous representative, whose class is the displayed diffusion. -/
theorem process_integral_equation : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T →
    process hB T hBmeas hBcont hb hσ x₀ hc t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t,
        b (process hB T hBmeas hBcont hb hσ x₀ hc s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) t ω := by
  have hprod := ae_of_ae_trim (natFiltration hBmeas).predictable_le_prod
    (driftClass_ae hB T hBmeas hBcont hb hσ x₀ hc)
  have hslice := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  filter_upwards [hslice, drift_eq_setIntegral_all T hBmeas
    (driftClass hB T hBmeas hBcont hb hσ x₀ hc)] with ω hω hd
  intro t ht
  have heq : (∫ s in Ioc (0 : ℝ≥0) t,
        ⇑(driftClass hB T hBmeas hBcont hb hσ x₀ hc) (s, ω) ∂timeMeasure) =
      ∫ s in Ioc (0 : ℝ≥0) t,
        b (process hB T hBmeas hBcont hb hσ x₀ hc s ω) ∂timeMeasure := by
    apply integral_congr_ae
    exact hω.filter_mono (MeasureTheory.ae_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl))
  change x₀ + driftContinuousMod T hBmeas _ t ω + _ = _
  rw [hd t ht, heq]

/-- At each fixed time the continuous Itô representative also agrees with the CLM integral.
No assertion of simultaneous equality for arbitrary Lp representatives is made. -/
theorem process_integral_equation_clm {t : ℝ≥0} (ht : t ≤ T) : ∀ᵐ ω ∂μ,
    process hB T hBmeas hBcont hb hσ x₀ hc t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t,
        b (process hB T hBmeas hBcont hb hσ x₀ hc s ω) ∂timeMeasure) +
      itoProcessCLM hB T t hBmeas
        (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) ω := by
  filter_upwards [process_integral_equation hB T hBmeas hBcont hb hσ x₀ hc,
    itoContinuousMod_modification hB T hBmeas hBcont
      (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) ht] with ω heq hi
  rw [heq t ht, hi]

/-- Fixed-time integrability follows from the drift Fubini estimate and the actual Itô L² class. -/
theorem process_integrable {t : ℝ≥0} (ht : t ≤ T) :
    Integrable (process hB T hBmeas hBcont hb hσ x₀ hc t) μ := by
  have hi : Integrable (itoContinuousMod T hBmeas
      (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) t) μ := by
    apply ((Lp.memLp (itoProcessCLM hB T t hBmeas
      (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc))).integrable (by norm_num)).congr
    exact (itoContinuousMod_modification hB T hBmeas hBcont
      (diffusionClass hB T hBmeas hBcont hb hσ x₀ hc) ht).symm
  exact ((integrable_const x₀).add (drift_integrable T hBmeas
    (driftClass hB T hBmeas hBcont hb hσ x₀ hc) ht)).add hi

include hB hBcont hb hσ hc in
/-- Existence packages the constructed process, rather than postulating solution fields. -/
theorem exists_solution : ∃ U : ℝ≥0 → Ω → ℝ,
    ∃ φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
    IsStronglyPredictable (natFiltration hBmeas) U ∧
    StronglyAdapted (natFiltration hBmeas) U ∧
    (∀ ω, U 0 ω = x₀) ∧
    MemLp (Function.uncurry U) 2 (trimMeasure_T (μ := μ) T hBmeas) ∧
    (∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) ∧
    (⇑φ =ᵐ[trimMeasure_T (μ := μ) T hBmeas] fun z => σ (U z.1 z.2)) ∧
    (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = x₀ +
      (∫ s in Ioc (0 : ℝ≥0) t, b (U s ω) ∂timeMeasure) +
      itoContinuousMod T hBmeas φ t ω) := by
  exact ⟨process hB T hBmeas hBcont hb hσ x₀ hc,
    diffusionClass hB T hBmeas hBcont hb hσ x₀ hc,
    process_stronglyPredictable hB T hBmeas hBcont hb hσ x₀ hc,
    process_stronglyAdapted hB T hBmeas hBcont hb hσ x₀ hc,
    process_zero hB T hBmeas hBcont hb hσ x₀ hc,
    process_memLp hB T hBmeas hBcont hb hσ x₀ hc,
    process_continuousOn hB T hBmeas hBcont hb hσ x₀ hc,
    diffusionClass_ae hB T hBmeas hBcont hb hσ x₀ hc,
    process_integral_equation hB T hBmeas hBcont hb hσ x₀ hc⟩

end Picard

/-- Every finite pair of Lipschitz constants admits a strictly positive Picard horizon. -/
theorem exists_small_horizon (Lb Lσ : ℝ≥0) :
    ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ) * Lb + Real.sqrt (T : ℝ) * Lσ < 1 := by
  have hf : Continuous (fun t : ℝ => t * Lb + Real.sqrt t * Lσ) := by fun_prop
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) 1
    (by norm_num)
  refine ⟨⟨δ / 2, by positivity⟩, ?_, ?_⟩
  · change (0 : ℝ) < δ / 2
    positivity
  change δ / 2 * Lb + Real.sqrt (δ / 2) * Lσ < 1
  have hdist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  have hh := hbound hdist
  simpa only [Real.sqrt_zero, zero_mul, zero_add, Real.dist_eq, sub_zero,
    abs_of_nonneg (by positivity : 0 ≤ δ / 2 * Lb + Real.sqrt (δ / 2) * Lσ)] using hh

/-- Globally clipped CIR coefficients therefore have an actual solution on a positive horizon.
The solution need not stay inside the clipping interval; no unclipped CIR claim is made. -/
theorem exists_clipped_solution (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    {F a b : ℝ} (hF : 0 < F) (ha : 0 < a) (hab : a ≤ b) (x₀ : ℝ) :
    ∃ T : ℝ≥0, 0 < T ∧ ∃ U : ℝ≥0 → Ω → ℝ,
      ∃ φ : Lp ℝ 2 (trimMeasure_T (μ := μ) T hBmeas),
      IsStronglyPredictable (natFiltration hBmeas) U ∧
      StronglyAdapted (natFiltration hBmeas) U ∧
      (∀ ω, U 0 ω = x₀) ∧
      MemLp (Function.uncurry U) 2 (trimMeasure_T (μ := μ) T hBmeas) ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t => U t ω) (Icc 0 T)) ∧
      (⇑φ =ᵐ[trimMeasure_T (μ := μ) T hBmeas]
        fun z => CIRLocalCoefficients.clippedDiffusion F a b (U z.1 z.2)) ∧
      (∀ᵐ ω ∂μ, ∀ t : ℝ≥0, t ≤ T → U t ω = x₀ +
        (∫ s in Ioc (0 : ℝ≥0) t,
          CIRLocalCoefficients.clippedDrift a b (U s ω) ∂timeMeasure) +
        itoContinuousMod T hBmeas φ t ω) := by
  obtain ⟨T, hT, hc⟩ := exists_small_horizon 1 (CIRLocalCoefficients.diffusionConstant F a)
  exact ⟨T, hT, exists_solution hB T hBmeas hBcont
    (CIRLocalCoefficients.clippedDrift_lipschitz a b)
    (CIRLocalCoefficients.clippedDiffusion_lipschitz hF ha hab) x₀ hc⟩

end ItoPort.CIRLocalSolution
