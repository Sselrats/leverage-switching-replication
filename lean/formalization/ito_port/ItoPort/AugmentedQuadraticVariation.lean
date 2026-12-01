import ItoPort.AugmentedPastFactor
import ItoPort.WeightedQuadraticVariation

/-!
# Weighted Brownian quadratic variation with augmented past weights

At each actual deterministic partition endpoint, conditional expectation and
clipping give a bounded raw past representative. A finite intersection of
probability-one events identifies the literal weighted sums, so the already
proved Brownian energy formula applies without evaluating a product-a.e.
coefficient identity at individual times.
-/

noncomputable section

namespace ItoPort.AugmentedQuadraticVariation

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.ItoIntegralL2 MathFin.ItoIsometryAdapted
open MathFin.ItoIntegralProcessLocalMartingaleGeneral
open scoped NNReal BigOperators Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {B : ℝ≥0 → Ω → ℝ}

def rawWeight (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (H : Fin n → Ω → ℝ) (K : ℝ)
    (i : Fin n) : Ω → ℝ :=
  AugmentedPastFactor.boundedRepresentative (μ := μ)
    (natFiltration hBmeas (time i.castSucc)) K (H i)

omit [IsProbabilityMeasure μ] in
theorem rawWeight_adapted (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (H : Fin n → Ω → ℝ) (K : ℝ) (i : Fin n) :
    AdaptedAt B (time i.castSucc) (rawWeight (μ := μ) hBmeas time H K i) :=
  adaptedAt_of_measurable_natural hBmeas
    (AugmentedPastFactor.boundedRepresentative_stronglyMeasurable _ K (H i)).measurable

omit [IsProbabilityMeasure μ] in
theorem rawWeight_bound (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (H : Fin n → Ω → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (i : Fin n) (ω : Ω) :
    |rawWeight (μ := μ) hBmeas time H K i ω| ≤ K :=
  AugmentedPastFactor.boundedRepresentative_bound _ K (H i) hK ω

theorem rawWeight_ae_eq (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (H : Fin n → Ω → ℝ) {K : ℝ}
    (hK : 0 ≤ K)
    (hH : ∀ i, StronglyMeasurable[augFiltration (μ := μ) hBmeas (time i.castSucc)] (H i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |H i ω| ≤ K) (i : Fin n) :
    rawWeight (μ := μ) hBmeas time H K i =ᵐ[μ] H i :=
  AugmentedPastFactor.boundedRepresentative_ae_eq
    ((natFiltration hBmeas).le _) (hH i) hK (hbound i)

theorem errorSum_ae_eq (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (H : Fin n → Ω → ℝ) {K : ℝ}
    (hK : 0 ≤ K)
    (hH : ∀ i, StronglyMeasurable[augFiltration (μ := μ) hBmeas (time i.castSucc)] (H i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |H i ω| ≤ K) :
    WeightedQuadraticVariation.errorSum B time (rawWeight (μ := μ) hBmeas time H K)
      =ᵐ[μ] WeightedQuadraticVariation.errorSum B time H := by
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n,
      rawWeight (μ := μ) hBmeas time H K i ω = H i ω :=
    ae_all_iff.mpr fun i => rawWeight_ae_eq hBmeas time H hK hH hbound i
  filter_upwards [hall] with ω hω
  simp only [WeightedQuadraticVariation.errorSum, hω]

theorem moments (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (htime : Monotone time)
    (H : Fin n → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ i, StronglyMeasurable[augFiltration (μ := μ) hBmeas (time i.castSucc)] (H i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |H i ω| ≤ K) :
    MemLp (WeightedQuadraticVariation.errorSum B time H) 2 μ ∧
      (∫ ω, WeightedQuadraticVariation.errorSum B time H ω ∂μ) = 0 ∧
      (∫ ω, WeightedQuadraticVariation.errorSum B time H ω ^ 2 ∂μ) =
        2 * ∑ i, (∫ ω, H i ω ^ 2 ∂μ) *
          ((time i.succ : ℝ) - time i.castSucc) ^ 2 := by
  let W := rawWeight (μ := μ) hBmeas time H K
  have hW (i : Fin n) : AdaptedAt B (time i.castSucc) (W i) :=
    rawWeight_adapted hBmeas time H K i
  have hW2 (i : Fin n) : MemLp (W i) 2 μ :=
    MemLp.of_bound (hW i |>.measurable hBmeas).aestronglyMeasurable K
      (ae_of_all μ fun ω => by
        simpa only [Real.norm_eq_abs] using rawWeight_bound hBmeas time H hK i ω)
  have he := errorSum_ae_eq hBmeas time H hK hH hbound
  refine ⟨(WeightedQuadraticVariation.errorSum_memLp_two hB hBmeas time htime W hW hW2).ae_eq he,
    ?_, ?_⟩
  · exact (integral_congr_ae he.symm).trans
      (WeightedQuadraticVariation.errorSum_mean hB hBmeas time htime W hW hW2)
  · calc
      _ = ∫ ω, WeightedQuadraticVariation.errorSum B time W ω ^ 2 ∂μ :=
        integral_congr_ae (he.symm.fun_comp fun x : ℝ => x ^ 2)
      _ = 2 * ∑ i, (∫ ω, W i ω ^ 2 ∂μ) *
          ((time i.succ : ℝ) - time i.castSucc) ^ 2 :=
        WeightedQuadraticVariation.errorSum_second_moment hB hBmeas time htime W hW hW2
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        exact integral_congr_ae
          ((rawWeight_ae_eq hBmeas time H hK hH hbound i).fun_comp fun x : ℝ => x ^ 2)

theorem second_moment_le_mesh (hB : IsPreBrownianReal B μ)
    (hBmeas : ∀ t, Measurable (B t)) {n : ℕ}
    (time : Fin (n + 1) → ℝ≥0) (htime : Monotone time)
    {T : ℝ≥0} (hT : time (Fin.last n) ≤ T)
    (H : Fin n → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ i, StronglyMeasurable[augFiltration (μ := μ) hBmeas (time i.castSucc)] (H i))
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |H i ω| ≤ K) :
    (∫ ω, WeightedQuadraticVariation.errorSum B time H ω ^ 2 ∂μ) ≤
      2 * K ^ 2 * (DriftQuadraticVariation.mesh time : ℝ) * T := by
  calc
    _ = ∫ ω, WeightedQuadraticVariation.errorSum B time
        (rawWeight (μ := μ) hBmeas time H K) ω ^ 2 ∂μ :=
      integral_congr_ae
        ((errorSum_ae_eq hBmeas time H hK hH hbound).symm.fun_comp fun x : ℝ => x ^ 2)
    _ ≤ _ := WeightedQuadraticVariation.errorSum_second_moment_le_mesh
      hB hBmeas time htime hT (rawWeight (μ := μ) hBmeas time H K)
      (rawWeight_adapted hBmeas time H K) hK
      (fun i => ae_of_all μ fun ω => rawWeight_bound hBmeas time H hK i ω)

theorem second_moment_tendsto_zero
    (hB : IsPreBrownianReal B μ) (hBmeas : ∀ t, Measurable (B t))
    {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (time : (k : ι) → Fin (n k + 1) → ℝ≥0)
    (htime : ∀ k, Monotone (time k)) {T : ℝ≥0}
    (hT : ∀ k, time k (Fin.last (n k)) ≤ T)
    (H : (k : ι) → Fin (n k) → Ω → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hH : ∀ k i,
      StronglyMeasurable[augFiltration (μ := μ) hBmeas (time k i.castSucc)] (H k i))
    (hbound : ∀ k i, ∀ᵐ ω ∂μ, |H k i ω| ≤ K)
    (hmesh : Tendsto (fun k => (DriftQuadraticVariation.mesh (time k) : ℝ)) l (𝓝 0)) :
    Tendsto (fun k => ∫ ω, WeightedQuadraticVariation.errorSum B (time k) (H k) ω ^ 2 ∂μ)
      l (𝓝 0) := by
  apply squeeze_zero (fun k => integral_nonneg fun ω => sq_nonneg _)
    (fun k => second_moment_le_mesh hB hBmeas (time k) (htime k) (hT k)
      (H k) hK (hH k) (hbound k))
  simpa only [mul_zero, zero_mul] using (hmesh.const_mul (2 * K ^ 2)).mul_const (T : ℝ)

end ItoPort.AugmentedQuadraticVariation
