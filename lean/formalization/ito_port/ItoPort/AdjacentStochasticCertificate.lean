import ItoPort.AdjacentStochasticRegularity
import ItoPort.CIRSingletonOccupation
import ItoPort.CIRConstructedProcess

/-!
# Actual adjacent Huber certificates for stochastic verification

The global absolute generator bound uses the proved two-sided chain-rule
estimate for the actual smooth maximum and the actual band/gap identities.
It does not infer an absolute bound from the verification inequality.
Small-cost band criteria then supply the all-jump strip and reward-generator
inequality. Singleton occupation transfers these pointwise facts to the
actual constructed CIR process without a transition-density hypothesis.
-/

noncomputable section
namespace ItoPort.AdjacentStochasticCertificate

open Switching Set Filter MeasureTheory ProbabilityTheory
open MathFin.ItoIntegralL2 MathFin.ItoIntegralCLM
open scoped BigOperators Topology NNReal ENNReal

variable {N : ℕ} {F eta cost : ℝ}
variable {level : Fin (N + 1) → ℝ} {g u w δ : Fin N → ℝ}

/-- Positivity and avoidance of the explicit finite exception set give
    exactly the regularity predicate used by the proved generator formula. -/
theorem regularAt_of_not_mem {x : ℝ} (hx : 0 < x)
    (hk : x ∉ AdjacentStochasticRegularity.exceptions F eta cost level g u w) :
    AdjacentHuberGenerator.RegularAt F eta cost level g u w x := by
  obtain ⟨hroot, hknots⟩ := AdjacentStochasticRegularity.not_mem_exceptions hk
  obtain ⟨hu, hw⟩ := AdjacentBiasGrowth.not_mem_knots_iff.mp hroot
  exact ⟨hx, hu, hw, hknots⟩

/-- A uniform global absolute bound for the actual Huber bias generator.
The constant may depend on the menu and the fixed positive switching cost,
but is independent of the state and the current label. -/
theorem uniform_generator_abs_bound (hF : 1 < F) (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin (N + 1), ∀ x : ℝ, 0 < x →
      x ∉ AdjacentStochasticRegularity.exceptions F eta cost level g u w →
      |GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level g u w k) x| ≤
        C * (1 + x) := by
  classical
  obtain ⟨D, hD, hd⟩ := AdjacentBiasGrowth.uniform_bounds (cost := cost) hF hb.roots
  let G := AdjacentBiasGrowth.generatorGrowth eta level g
  have hG : 0 ≤ G := AdjacentBiasGrowth.generatorGrowth_nonneg eta level g
  let H := 2 * G + (D + D) ^ 2 / (F * cost)
  have hFp : 0 < F := lt_trans zero_lt_one hF
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨(∑ _k : Fin (N + 1), G) + ∑ _r : Fin N, H,
    add_nonneg (Finset.sum_nonneg fun _ _ => hG) (Finset.sum_nonneg fun _ _ => hH),
    fun k x hx hk => ?_⟩
  have hr := regularAt_of_not_mem hx hk
  have hroot := (AdjacentStochasticRegularity.not_mem_exceptions hk).1
  have hbar (j : Fin (N + 1)) :
      |GeneratorIdentity.generator F (AdjacentBias.barBias F eta cost level g u w j) x| ≤
        G * (1 + x) := AdjacentBiasGrowth.generator_abs_le hF hb.roots hx hroot j
  have hlocal (r : Fin N) :
      |GeneratorIdentity.generator F (AdjacentHuberGenerator.localBias F eta cost level g u w r) x| ≤
        H * (1 + x) := by
    have htwice (j : Fin (N + 1)) :
        DifferentiableAt ℝ (deriv (AdjacentBias.barBias F eta cost level g u w j)) x :=
      ((AdjacentBiasGrowth.barBias_C2_away hF hb.roots hroot j).derivWithin
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h := AdjacentHuberGenerator.generator_smoothMax_abs_le hFp hc hx.le
      ((AdjacentBias.barBias_C1 hF hb.roots cost r.castSucc).differentiable one_ne_zero)
      ((AdjacentBias.barBias_C1 hF hb.roots cost r.succ).differentiable one_ne_zero)
      (htwice r.castSucc) (htwice r.succ)
      (by simpa only [AdjacentBias.adjacent_difference] using (hr.2.2.2 r).1)
      (by simpa only [AdjacentBias.adjacent_difference] using (hr.2.2.2 r).2)
      (hd r.castSucc x hx.le).1 (hd r.succ x hx.le).1
    change |GeneratorIdentity.generator F (AdjacentHuberGenerator.localBias F eta cost level g u w r) x| ≤
      _ at h
    calc
      _ ≤ G * (1 + x) + G * (1 + x) + ((D + D) ^ 2 / (F * cost)) * x :=
        h.trans (add_le_add (add_le_add (hbar r.castSucc) (hbar r.succ)) le_rfl)
      _ ≤ H * (1 + x) := by
        dsimp [H]
        nlinarith [show 0 ≤ (D + D) ^ 2 / (F * cost) by positivity]
  calc
    _ ≤ (∑ j : Fin (N + 1), |GeneratorIdentity.generator F
        (AdjacentBias.barBias F eta cost level g u w j) x|) +
        ∑ r : Fin N, |GeneratorIdentity.generator F
          (AdjacentHuberGenerator.localBias F eta cost level g u w r) x| :=
      AdjacentHuberGenerator.generator_bias_abs_le_sum hc hb hsep hr k
    _ ≤ (∑ _j : Fin (N + 1), G * (1 + x)) + ∑ _r : Fin N, H * (1 + x) :=
      add_le_add (Finset.sum_le_sum fun j _ => hbar j)
        (Finset.sum_le_sum fun r _ => hlocal r)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, add_mul]

/-- The existing actual small-cost construction supplies the generator
inequality pointwise off the explicit finite set, rather than only under
an externally supplied state distribution. -/
theorem criteria_generator_le (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ)
    {x : ℝ} (hx : 0 < x)
    (hk : x ∉ AdjacentStochasticRegularity.exceptions F eta cost level
      (SmallCostAdjacentLower.pairValue F eta level cost) u w) (k : Fin (N + 1)) :
    GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level
        (SmallCostAdjacentLower.pairValue F eta level cost) u w k) x +
      GeneratorIdentity.reward eta (level k) x ≤
        SmallCostAdjacentLower.incrementSum F eta level cost :=
  AdjacentHuberGenerator.generator_bias_le_of_regular hF hc
    (hb.pairBand hF heta hc hnonneg hlevel)
    (fun r s hrs => (hb.strict_separation r s hrs).le) hnonneg hlevel
    (fun r y hy k hl hu => hb.reward_gap r y ⟨hy.1.le, hy.2.le⟩ k hl hu)
    (fun r y hy => (hb.error_lt r y ⟨hy.1.le, hy.2.le⟩).le)
    (regularAt_of_not_mem hx hk) k

/-- All deterministic inputs for stochastic verification of the actual
small-cost adjacent Huber family, with one shared finite exception set. -/
theorem criteria_certificate (hF : 1 < F) (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) :
    let f := AdjacentHuberFamily.bias F eta cost level
      (SmallCostAdjacentLower.pairValue F eta level cost) u w
    ∃ (D : Finset ℝ) (K C : ℝ), 0 ≤ K ∧ 0 ≤ C ∧
      (∀ k : Fin (N + 1), ContDiffOn ℝ 1 (f k) (Ioi 0) ∧
        ContDiffOn ℝ 2 (f k) (Ioi 0 \ (D : Set ℝ))) ∧
      (∀ k x, 0 < x → |deriv (f k) x| ≤ K ∧ |f k x| ≤ K * (1 + x)) ∧
      (∀ a : ℝ, 0 < a → ∀ b : ℝ, ∃ L : ℝ≥0,
        ∀ k x, x ∈ Icc a b → x ∉ D → |iteratedDeriv 2 (f k) x| ≤ L) ∧
      (∀ k x, 0 < x → x ∉ D →
        |GeneratorIdentity.generator F (f k) x| ≤ C * (1 + x)) ∧
      (∀ k l x, f l x - f k x ≤ cost) ∧
      (∀ k x, 0 < x → x ∉ D → GeneratorIdentity.generator F (f k) x +
        GeneratorIdentity.reward eta (level k) x ≤
          SmallCostAdjacentLower.incrementSum F eta level cost) := by
  classical
  dsimp only
  let g := SmallCostAdjacentLower.pairValue F eta level cost
  have hp : AdjacentHuberFamily.Bands F eta cost level g u w :=
    hb.pairBand hF heta hc hnonneg hlevel
  have hsep : ∀ r s, r < s → w s ≤ u r := fun r s hrs => (hb.strict_separation r s hrs).le
  let D := (AdjacentStochasticRegularity.exceptions_finite hp).toFinset
  have hD : (D : Set ℝ) = AdjacentStochasticRegularity.exceptions F eta cost level g u w :=
    Set.Finite.coe_toFinset _
  have hmem {x : ℝ} (hx : x ∉ D) :
      x ∉ AdjacentStochasticRegularity.exceptions F eta cost level g u w := by
    simpa only [← hD, Finset.mem_coe] using hx
  obtain ⟨K, hK, hk⟩ := AdjacentHuberFamily.uniform_bounds hF hc hp.roots
  obtain ⟨C, hC, hgen⟩ := uniform_generator_abs_bound hF hc hp hsep
  refine ⟨D, K, C, hK, hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hD] using (AdjacentStochasticRegularity.positive_piecewise_C2 hF hc hp).2
  · exact fun k x hx => hk k x hx.le
  · intro a ha b
    obtain ⟨L, hL, hl⟩ := AdjacentStochasticRegularity.uniform_iteratedDeriv_two_bound hF hc hp.roots ha b
    exact ⟨⟨L, hL⟩, fun k x hx hnot => hl k x hx (hmem hnot)⟩
  · exact fun k x hx hnot => hgen k x hx (hmem hnot)
  · exact AdjacentHuberFamily.all_jump_inequality hc hp hsep
  · exact fun k x hx hnot => criteria_generator_le hF heta hc hnonneg hlevel hb hx (hmem hnot) k

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

variable (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
  (hBcont : ∀ ω, Continuous (fun t => B t ω))
  (x₀ : ℝ) (hF : 1 < F) (hx₀ : 0 < x₀)

local notation "X" => CIRUnclippedPath.process hB hBmeas hBcont F x₀ hF hx₀

/-- Actual occupation estimates supply the common product-a.e. regularity
    event for every label; no absolute continuity of a state law is assumed. -/
theorem regular_product_ae
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      0 < X z.1 z.2 ∧ X z.1 z.2 ∉
        AdjacentStochasticRegularity.exceptions F eta cost level g u w := by
  have he := CIRSingletonOccupation.ae_avoid_countable hB hBmeas hBcont F x₀ hF hx₀ T
    (AdjacentStochasticRegularity.exceptions_finite hb).countable
  exact he.mono fun z hz =>
    ⟨(CIRConstructedProcess.construct hB hBmeas hBcont F x₀ hF hx₀).positive z.1 z.2, hz⟩

theorem generator_abs_bound_product_ae (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ≥0, ∀ᵐ z ∂(timeMeasure_T T).prod μ,
      ∀ k : Fin (N + 1),
        |GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level g u w k)
          (X z.1 z.2)| ≤ C * (1 + X z.1 z.2) := by
  obtain ⟨C, hC, hc'⟩ := uniform_generator_abs_bound hF hc hb hsep
  refine ⟨C, hC, fun T => ?_⟩
  filter_upwards [regular_product_ae hB hBmeas hBcont x₀ hF hx₀ hb T] with z hz
  exact fun k => hc' k _ hz.1 hz.2

/-- Genuine integrability of the literal generator along the actual CIR
state follows from the explicit two-sided growth bound and the proved first
moment, including the exceptional set via zero occupation. -/
theorem generator_integrable_product (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (T : ℝ≥0) (k : Fin (N + 1)) :
    Integrable (fun z => GeneratorIdentity.generator F
      (AdjacentHuberFamily.bias F eta cost level g u w k) (X z.1 z.2))
        ((timeMeasure_T T).prod μ) := by
  obtain ⟨C, _, hbound⟩ := generator_abs_bound_product_ae hB hBmeas hBcont x₀ hF hx₀ hc hb hsep
  let S := CIRConstructedProcess.construct hB hBmeas hBcont F x₀ hF hx₀
  have hi : Integrable (fun z : ℝ≥0 × Ω => C * (1 + S.process z.1 z.2))
      ((timeMeasure_T T).prod μ) :=
    ((integrable_const (1 : ℝ)).add (S.integrable_prod T)).const_mul C
  apply hi.mono'
    ((AdjacentHuberGenerator.generator_measurable F _).comp S.measurable).aestronglyMeasurable
  filter_upwards [hbound T] with z hz
  simpa only [Real.norm_eq_abs, Function.comp_def, Function.uncurry_def, S,
    CIRConstructedProcess.construct] using hz k

/-- The same actual generator bound remains genuinely integrable after
arbitrary measurable finite-label selection; independence is not required. -/
theorem selected_generator_integrable_product (hc : 0 < cost)
    (hb : AdjacentHuberFamily.Bands F eta cost level g u w)
    (hsep : ∀ r s, r < s → w s ≤ u r) (T : ℝ≥0)
    {α : ℝ≥0 × Ω → Fin (N + 1)} (hα : Measurable α) :
    Integrable (fun z => GeneratorIdentity.generator F
      (AdjacentHuberFamily.bias F eta cost level g u w (α z)) (X z.1 z.2))
        ((timeMeasure_T T).prod μ) := by
  obtain ⟨C, _, hbound⟩ := generator_abs_bound_product_ae hB hBmeas hBcont x₀ hF hx₀ hc hb hsep
  let S := CIRConstructedProcess.construct hB hBmeas hBcont F x₀ hF hx₀
  have hi : Integrable (fun z : ℝ≥0 × Ω => C * (1 + S.process z.1 z.2))
      ((timeMeasure_T T).prod μ) :=
    ((integrable_const (1 : ℝ)).add (S.integrable_prod T)).const_mul C
  apply hi.mono'
    ((measurable_from_prod_countable_right
      (f := fun z : Fin (N + 1) × ℝ => GeneratorIdentity.generator F
        (AdjacentHuberFamily.bias F eta cost level g u w z.1) z.2)
      (fun k => by
        simpa only using AdjacentHuberGenerator.generator_measurable F
          (AdjacentHuberFamily.bias F eta cost level g u w k))).comp
        (hα.prodMk S.measurable)).aestronglyMeasurable
  filter_upwards [hbound T] with z hz
  simpa only [Real.norm_eq_abs, Function.comp_def, Function.uncurry_def, S,
    CIRConstructedProcess.construct] using hz (α z)

/-- Actual CIR product-a.e. verification inequality, simultaneously for all
labels and therefore usable with any measurable switching-label process. -/
theorem criteria_generator_le_product_ae (heta : 0 < eta) (hc : 0 < cost)
    (hnonneg : ∀ k, 0 ≤ level k) (hlevel : StrictMono level)
    (hb : SmallCostAdjacentCriteria.Bands F eta level cost u w δ) (T : ℝ≥0) :
    ∀ᵐ z ∂(timeMeasure_T T).prod μ, ∀ k : Fin (N + 1),
      GeneratorIdentity.generator F (AdjacentHuberFamily.bias F eta cost level
          (SmallCostAdjacentLower.pairValue F eta level cost) u w k) (X z.1 z.2) +
        GeneratorIdentity.reward eta (level k) (X z.1 z.2) ≤
          SmallCostAdjacentLower.incrementSum F eta level cost := by
  filter_upwards [regular_product_ae hB hBmeas hBcont x₀ hF hx₀
    (hb.pairBand hF heta hc hnonneg hlevel) T] with z hz
  exact fun k => criteria_generator_le hF heta hc hnonneg hlevel hb hz.1 hz.2 k

end ItoPort.AdjacentStochasticCertificate
